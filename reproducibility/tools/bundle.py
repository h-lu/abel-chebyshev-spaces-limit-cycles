"""Create or verify the fixed inventory for this edition of the paper."""
from __future__ import annotations

import argparse
import gzip
from hashlib import sha256
from io import BytesIO
from pathlib import Path
import re
import tarfile

ROOT = Path(__file__).resolve().parents[1]
NAME = "abel-mainline-a4-20261227"
ARCHIVE = ROOT / "archive" / (NAME + ".tar.gz")
INDEX = "SHA256SUMS"
EPOCH = 1798243200
FILES = tuple(sorted("""
Makefile
README.md
evidence/README.md
evidence/build-inputs.txt
evidence/changes.txt
evidence/data/prescribed.txt
evidence/data/structure.txt
evidence/document.txt
evidence/identities.txt
evidence/rational-example.md
evidence/scales.txt
evidence/source/prescribed.py
evidence/source/rational.py
evidence/source/structure.py
figures/matching.tex
notes/NUMBERING.tsv
notes/PROOF-MAP.md
notes/SOURCE-LINES.tsv
output/pdf/abel-mainline-a4.pdf
output/tex/abel-mainline-a4.tex
paper/exhaustion.tex
paper/finite.tex
paper/introduction.tex
paper/inward.tex
paper/main.tex
paper/outward.tex
paper/references.tex
paper/return.tex
tools/build_inputs.py
tools/check_changes.py
tools/bundle.py
tools/check_document.py
tools/check_identities.py
tools/check_scales.py
tools/onefile.py
tools/restore.py
""".split()))


def require(ok: bool, message: str) -> None:
    if not ok:
        raise ValueError(message)


def collect() -> dict[str, bytes]:
    """Read plain files only and check all relative Markdown links."""
    require(len(set(FILES)) == len(FILES), "duplicate inventory entry")
    result = {}
    for name in FILES:
        path = ROOT / name
        require(path.resolve(strict=True) == path and path.is_file()
                and path.stat().st_nlink == 1, f"expected a regular file: {name}")
        data = path.read_bytes()
        require(len(data) > 0, f"empty file: {name}")
        if path.suffix != ".pdf":
            content = data.decode("utf-8")
            require(str(ROOT) not in content and "\x00" not in content, name)
            if name.endswith(".md"):
                for link in re.findall(r"\]\(([^)\s]+)\)", content):
                    if not link.startswith("https://"):
                        # The index is generated after the first collection.
                        target = (path.parent / link.split("#")[0]).resolve()
                        require(target.relative_to(ROOT).as_posix() in (*FILES, INDEX),
                                f"missing target: {link}")
        result[name] = data
    return result


def manifest(files: dict[str, bytes]) -> bytes:
    return "".join(f"{sha256(files[name]).hexdigest()}  {name}\n"
                   for name in FILES).encode("ascii")


def encode(files: dict[str, bytes]) -> bytes:
    buffer = BytesIO()
    with gzip.GzipFile(fileobj=buffer, mode="wb", filename="", mtime=EPOCH,
                       compresslevel=9) as compressed:
        with tarfile.open(fileobj=compressed, mode="w", format=tarfile.USTAR_FORMAT) as tar:
            for name, data in sorted(files.items()):
                item = tarfile.TarInfo(NAME + "/" + name)
                item.size = len(data)
                item.mtime = EPOCH
                item.mode = 0o644
                tar.addfile(item, BytesIO(data))
    return buffer.getvalue()


def verify() -> tuple[dict[str, bytes], bytes]:
    """Validate all names, headers, file contents and the manifest before use."""
    files = collect()
    index = ROOT / INDEX
    require(index.resolve(strict=True) == index and index.is_file() and
            index.read_bytes() == manifest(files), "manifest mismatch")
    files[INDEX] = index.read_bytes()
    require(ARCHIVE.resolve() == ARCHIVE and not ARCHIVE.is_symlink(), "archive path")
    if ARCHIVE.exists():
        require(ARCHIVE.is_file(), "expected an archive file")
        stream = ARCHIVE.read_bytes()
        print("Checking the archive in archive/")
    else:
        stream = encode(files)
        print("Checking an in-memory archive of the extracted files")
    result = {}
    with tarfile.open(fileobj=BytesIO(stream), mode="r:gz") as tar:
        for item, name in zip(tar, sorted(files), strict=True):
            require(item.name == NAME + "/" + name and item.type == tarfile.REGTYPE
                    and not item.linkname and not item.pax_headers
                    and item.uid == item.gid == 0 and item.mode == 0o644
                    and item.mtime == EPOCH and item.size == len(files[name]),
                    f"unexpected member at {name}")
            data = tar.extractfile(item).read()
            require(data == files[name], f"different archived contents: {name}")
            result[name] = data
    print(f"{len(FILES)} manifest entries and {len(result)} unique regular archive members")
    print("Sorted paths, file types, metadata and all bytes agree")
    print("Manifest SHA256", sha256(result[INDEX]).hexdigest())
    require(stream == encode(result), "archive encoding")
    print("Archive SHA256", sha256(stream).hexdigest())
    return result, stream


def write() -> None:
    files = collect()
    files[INDEX] = manifest(files)
    archive = encode(files)
    ARCHIVE.parent.mkdir(exist_ok=True)
    for path in (ROOT / INDEX, ARCHIVE):
        require(path.resolve() == path and not path.is_symlink()
                and (not path.exists() or path.is_file() and path.stat().st_nlink == 1),
                f"invalid output: {path.name}")
    (ROOT / INDEX).write_bytes(files[INDEX])
    ARCHIVE.write_bytes(archive)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate the index and tarball")
    if parser.parse_args().write:
        write()
    verify()
