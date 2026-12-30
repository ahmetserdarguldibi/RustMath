"""Run the main CI checks on the last commit before pushing it.

The commit is checked out in a temporary folder, as on GitHub, so files that exist only on this
computer (uncommitted changes, sibling projects, path overrides) cannot hide a failure.
"""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]

# Each command must also appear in .github/workflows/ci.yml; main() checks that.
CHECKS = [
    "cargo clippy --locked --workspace --exclude rustmath-qt --all-targets -- -D warnings",
    "cargo test --locked --workspace --exclude rustmath-qt",
    "cargo run --locked -p rustmath-universal --bin lab",
    "cargo test --locked -p rustmath-plot --features carbonplot",
    "cargo check --locked --manifest-path crates/rustmath-py/Cargo.toml",
    "cargo test --locked --manifest-path crates/rustmath-wasm/Cargo.toml --lib",
    "cargo run --locked -p rustmath-layout --example gallery",
    "cargo doc --locked --workspace --exclude rustmath-qt --no-deps --features rustmath-plot/carbonplot",
]
STUDIO = [
    "cargo clippy --locked -p rustmath-qt --all-targets -- -D warnings",
    "cargo test --locked -p rustmath-qt --lib",
]


def git(*args, cwd=ROOT):
    return subprocess.run(
        ["git", *args], cwd=cwd, check=True, stdout=subprocess.PIPE, text=True
    ).stdout.strip()


def checkout(commit):
    """Reuse one folder so that later runs only rebuild what changed."""
    # Each clone gets its own folder, because a worktree only knows its own clone's commits.
    clone = hashlib.sha256(str(ROOT).encode()).hexdigest()[:8]
    tree = Path(tempfile.gettempdir()) / f"rustmath-check-{clone}"
    linked = (tree / ".git").exists() and subprocess.run(
        ["git", "rev-parse", "HEAD"], cwd=tree, capture_output=True
    ).returncode == 0
    if not linked:
        # Missing, or left over from a deleted clone at the same path.
        if tree.exists():
            shutil.rmtree(tree)
        git("worktree", "prune")
        git("worktree", "add", "--detach", str(tree), commit)
    git("checkout", "--force", "--detach", commit, cwd=tree)
    git("clean", "-ffdxq", "-e", "target", cwd=tree)
    return tree


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--no-studio", action="store_true", help="skip the Qt Studio checks (Windows only)"
    )
    args = parser.parse_args()
    studio = os.name == "nt" and not args.no_studio

    commit = git("rev-parse", "HEAD")
    if git("status", "--porcelain"):
        print("Note: uncommitted changes are not checked, because a push does not send them.")
    tree = checkout(commit)
    workflow = (tree / ".github/workflows/ci.yml").read_text(encoding="utf-8")
    missing = [c for c in CHECKS + STUDIO if not re.search(re.escape(c) + r"(?!\S)", workflow)]
    if missing:
        sys.exit("tools/check.py no longer matches ci.yml:\n  " + "\n  ".join(missing))

    print(f"Checking {commit[:8]} in {tree}", flush=True)
    failed = []
    for command in CHECKS + (STUDIO if studio else []):
        print(f"\n> {command}", flush=True)
        start = time.monotonic()
        # The lab prints a long JSON report; its exit code is what matters here.
        quiet = subprocess.DEVNULL if command.endswith("--bin lab") else None
        code = subprocess.run(command.split(), cwd=tree, stdout=quiet).returncode
        print(f"{'ok' if code == 0 else 'FAILED'} in {time.monotonic() - start:.0f} s", flush=True)
        if code:
            failed.append(command)

    if not studio:
        print("\nStudio was not checked.")
    if failed:
        sys.exit("\nDo not push yet. Failed:\n  " + "\n  ".join(failed))
    print("\nAll checks passed.")


if __name__ == "__main__":
    main()
