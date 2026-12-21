"""Fetch the digest-checked Linux inputs shared by the replay drivers."""

import sys
from hashlib import sha256
from pathlib import Path
from urllib.request import urlopen

BASE = "https://raw.githubusercontent.com/gregkh/linux/v6.18.64/"


def fetch(directory: Path) -> None:
    root = Path(__file__).resolve().parents[1] / "linux"
    for manifest in (root / "replay/sources.sha256", root / "automatic/sources.sha256"):
        for line in manifest.read_text().splitlines():
            digest, name = line.split()
            dest = directory / name
            if not dest.resolve().is_relative_to(directory.resolve()):
                raise ValueError(f"Invalid Linux path {name}")
            with urlopen(BASE + name, timeout=40) as response:
                data = response.read()
            if sha256(data).hexdigest() != digest:
                raise ValueError(f"Unexpected Linux input {name}")
            dest.parent.mkdir(parents=True, exist_ok=True)
            with dest.open("xb") as out:
                out.write(data)


if __name__ == "__main__":
    fetch(Path(sys.argv[1]))
