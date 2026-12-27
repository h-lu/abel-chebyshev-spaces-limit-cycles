"""Exact clean-room check of a trusted local edition, including both TeX builds.

The scratch directory is new on each invocation and retained under .work/.
The document and its maps are regenerated.
Mathematical programs and records are checked by hash only.
"""
from __future__ import annotations

from datetime import datetime, timedelta, timezone
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import mkdtemp

from bundle import ARCHIVE, FILES, NAME, ROOT, require, verify

PDF = "output/pdf/abel-mainline-a4.pdf"
ONE = "output/tex/abel-mainline-a4.tex"
LINES = "notes/SOURCE-LINES.tsv"
NUMBERS = "notes/NUMBERING.tsv"
JST = timezone(timedelta(hours=9))
# Page 4, 144 dpi, crop including both rows, all data and the caption.
FIGURE = {
    "color": "e20082c75aba3d5ba77f2a7d4c265b10eccad088dfb8a5307f7fcb45e06b27f3",
    "gray": "4bb78cf9b1fdc4825a40cb247ebdc465abdce102cca2cfc7f5b0ce410d77893c",
}


def stamp() -> str:
    return datetime.now(JST).strftime("%Y-%m-%d %H:%M:%S JST")


def compare(first: Path, second: Path) -> None:
    require(first.read_bytes() == second.read_bytes(), f"comparison failed: {first.name}")


def recorder(directory: Path, stem: str, expected: set[Path]) -> set[Path]:
    """Forbid inputs from the enclosing project or earlier local builds."""
    lines = (directory / (stem + ".fls")).read_text().splitlines()
    base = Path(lines[0].removeprefix("PWD "))
    inputs = {(base / x[6:]).resolve(strict=True) for x in lines if x.startswith("INPUT ")}
    local = {p for p in inputs if p.is_relative_to(ROOT)}
    require(local == expected | {directory / (stem + ext) for ext in (".aux", ".out")},
            f"unexpected local input for {stem}")
    log = (directory / (stem + ".log")).read_text(errors="replace")
    require(not re.search(r"Warning|warning |Undefined|Overfull|Underfull|^!|Missing character",
                          log, re.M), f"{stem} log diagnostics")
    return inputs - local


def restore() -> None:
    print("Restore started", stamp())
    files, stream = verify()
    work = ROOT / ".work"
    require(work.resolve() == work, "scratch directory path")
    work.mkdir(exist_ok=True)
    scratch = Path(mkdtemp(prefix="restore-", dir=work))
    tree = scratch / NAME
    tree.mkdir()
    for name, data in files.items():
        path = tree / name
        path.parent.mkdir(parents=True, exist_ok=True)
        with path.open("xb") as destination:
            destination.write(data)
        compare(path, ROOT / name)
    require({p.relative_to(tree).as_posix() for p in tree.rglob("*") if p.is_file()}
            == set(files), "extracted inventory")
    print("New directory, all extracted bytes match the package root")

    def run(label: str, *args: str) -> bytes:
        process = subprocess.run(args, cwd=tree, capture_output=True,
                                 env={**os.environ, "TMPDIR": str(scratch),
                                      "PYTHONDONTWRITEBYTECODE": "1"})
        (scratch / (label + ".log")).write_bytes(process.stdout + process.stderr)
        if process.returncode:
            raise RuntimeError(f"{label} failed, see {scratch / (label + '.log')}")
        return process.stdout

    run("initial", "make", "verify")
    print(f"Initial make verify passed for {len(FILES)} files")
    python = (sys.executable, "-B")
    # Remove the generated deliverables from the restored tree before the build.
    for name in (PDF, ONE, LINES, NUMBERS):
        (tree / name).rename(scratch / Path(name).name)
    require(not (tree / ".work").exists(), "unexpected build directory")
    run("project", "make", "pdf")
    compare(tree / PDF, scratch / "abel-mainline-a4.pdf")
    compare(tree / PDF, ROOT / PDF)
    print("Fresh modular build identical to both archived and deposited PDF")
    inputs = run("inputs", *python, "tools/build_inputs.py")
    require(inputs == files["evidence/build-inputs.txt"], "TeX input fingerprints")
    print(inputs.splitlines()[0].decode())
    print("All recorded program and input fingerprints match")
    run("source", "make", "source")
    for name in (ONE, LINES):
        compare(tree / name, scratch / Path(name).name)
    print("Regenerated one-file edition and source line map identical to archived files")
    print("One-file TeX SHA256", sha256(files[ONE]).hexdigest())
    document = run("document", *python, "tools/check_document.py", "--write-map")
    compare(tree / NUMBERS, scratch / Path(NUMBERS).name)
    require(document == files["evidence/document.txt"], "document report")
    print(document.decode().strip())
    print("Mathematical programs and records verified by the file manifest only")
    single = tree / ".work/single"
    require(not single.exists(), "single-file build directory already exists")
    run("single", "make", "standalone")
    compare(single / "abel-mainline-a4.pdf", scratch / "abel-mainline-a4.pdf")
    modular_inputs = {tree / p for p in FILES if p.startswith(("paper/", "figures/"))}
    external = recorder(tree / ".work/build", "main", modular_inputs)
    require(external == recorder(single, "abel-mainline-a4", {single / "abel-mainline-a4.tex"}),
            "different external inputs")
    print("Isolated one-file build identical, only its own source and auxiliaries read locally")
    print("Both final TeX passes used the same external inputs and passed log checks")

    run("ghostscript", "gs", "-q", "-dSAFER", "-dBATCH", "-dNOPAUSE", "-dPDFSTOPONERROR",
        "-sDEVICE=nullpage", PDF)
    require(not (scratch / "ghostscript.log").read_bytes(), "Ghostscript diagnostics")
    print("Ghostscript processed the complete PDF without diagnostics")
    original = run("text-original", "pdftotext", "-layout", str(scratch / "abel-mainline-a4.pdf"), "-")
    rebuilt = run("text-rebuilt", "pdftotext", "-layout", PDF, "-")
    require(original == rebuilt and rebuilt.count(b"\f") == 20, "layout text")
    fonts = run("fonts", "pdffonts", PDF).splitlines()[2:]
    require(len(fonts) == 24 and all(re.search(rb"\byes\s+yes\s+yes\s+\d+\s+\d+\s*$", f)
                                     for f in fonts), "font embedding or Unicode maps")
    require(len(run("images", "pdfimages", "-list", PDF).splitlines()) == 2, "raster image")
    print("Poppler layout text identical, 24 embedded font subsets with Unicode maps, no raster images")
    for mode, expected in FIGURE.items():
        label = "figure-" + mode
        output = scratch / label
        options = ["-gray"] if mode == "gray" else []
        run(label, "pdftoppm", "-singlefile", "-r", "144", "-f", "4", "-l", "4",
            "-x", "185", "-y", "805", "-W", "820", "-H", "231", *options,
            "-png", PDF, str(output))
        digest = sha256(output.with_suffix(".png").read_bytes()).hexdigest()
        require(digest == expected, f"different rendering: {mode}")
        print(f"Verified Figure 1 at 144 dpi ({mode}), PNG SHA256 {digest}")
    run("final", "make", "verify")
    print(f"Final make verify passed for {len(FILES)} files")
    run("repack", *python, "tools/bundle.py", "--write")
    require((tree / ARCHIVE.relative_to(ROOT)).read_bytes() == stream, "repacked bytes")
    print("Repacked archive identical to the input byte stream")
    print("Restore finished", stamp())


if __name__ == "__main__":
    restore()
