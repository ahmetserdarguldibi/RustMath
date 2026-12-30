"""Check distributed release binaries against fixed digests and CLI examples."""
import argparse
import hashlib
from pathlib import Path
import tarfile
import tempfile
import zipfile

from check_compatibility import check_values, compare

PINS = {
    "rustmath-v0.2.0-linux-x86_64.tar.gz": "9572fca30ed4031a782fbea0e5afb112d85cc6811dc363fbef5b29395e07cc52",
    "rustmath-v0.2.0-windows-x86_64.zip": "3546b3656bfd1858a473bc873ec1bb70d0806d8ee10d64fa998fea5dd7830957",
    "rustmath-v0.3.0-linux-x86_64.tar.gz": "3083955908d32ff2f2c1c16adc939a703a52618f968b22e391043ba258734a5d",
    "rustmath-v0.3.0-windows-x86_64.zip": "77647c985f1f653388f95da828d9a4ed3035a64490c532da6e99a0e61ec088eb",
    "rustmath-v0.4.0-linux-x86_64.tar.gz": "fee1303d2b7fa36e689b43f5c6588373697ae6e7c75243cb0dcc4c46f177a569",
    "rustmath-v0.4.0-windows-x86_64.zip": "9d62afe53524a728b510e973659e5bef553fd572f022c6b581e958e44a48bc8c",
}


def check(archive, candidate):
    if hashlib.sha256(archive.read_bytes()).hexdigest() != PINS[archive.name]:
        raise ValueError("Release checksum mismatch")
    windows = archive.suffix == ".zip"
    exe = "rustmath-cli.exe" if windows else "rustmath-cli"
    member = archive.name.removesuffix(".zip" if windows else ".tar.gz") + "/" + exe
    if windows:
        with zipfile.ZipFile(archive) as bundle:
            data = bundle.read(member)
    else:
        with tarfile.open(archive, "r:gz") as bundle:
            data = bundle.extractfile(member).read()
    with tempfile.TemporaryDirectory() as tmp:
        cli = Path(tmp) / exe
        cli.write_bytes(data)
        cli.chmod(0o700)
        if candidate:
            compare(candidate, cli)
        else:
            check_values(cli)
        print(f"Verified {archive.name}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--candidate", type=Path)
    args = parser.parse_args()
    check(args.archive, args.candidate)
