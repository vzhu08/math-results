"""Fetch the pinned upstream Lean sources for this proof and verify their hashes."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
from urllib.request import urlopen

ROOT = Path(__file__).resolve().parent
UPSTREAM = {
    "Papers": ("google-deepmind/formal-papers-2026", "704d409a167f1834d9c4b31e8c03bba27373ed83", "arxiv/2608.22078/"),
    "PaperLib": ("google-deepmind/formal-papers", "73c76b4ba5589d4214cc55baeacc7d3984d29c86", ""),
    "TauCeti": ("TauCetiProject/TauCeti", "d91980bdc255e6e50506be147ad9bcb88eb9fcc0", ""),
}


def digest(data):
    return sha256(data.decode("utf-8").replace("\r\n", "\n").rstrip().encode()).hexdigest()


def check_one(line):
    expected, name = line.split()
    kind = name.split("/")[0]
    repo, rev, prefix = UPSTREAM[kind]
    path = ROOT / name
    if not path.resolve().is_relative_to(ROOT) or path.suffix != ".lean":
        raise ValueError(name)
    if path.exists():
        if digest(path.read_bytes()) != expected:
            raise ValueError(f"Existing file has unexpected content: {name}")
        return
    url = f"https://raw.githubusercontent.com/{repo}/{rev}/{prefix}{name}"
    with urlopen(url, timeout=60) as response:
        data = response.read()
    if digest(data) != expected:
        raise ValueError(f"Dependency verification failed for {name}")
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as out:
        out.write(data)


if __name__ == "__main__":
    entries = (ROOT / "sources.sha256").read_text().splitlines()
    with ThreadPoolExecutor(max_workers=4) as workers:
        list(workers.map(check_one, entries))
    print(f"Verified {len(entries)} files.")
