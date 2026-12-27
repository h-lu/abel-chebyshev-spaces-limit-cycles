"""Fingerprint the last local TeX pass by file contents without installation paths."""
from __future__ import annotations

import argparse
from collections import Counter
from hashlib import sha256
from pathlib import Path
from shutil import which

ROOT = Path(__file__).resolve().parents[1]
PAPER = ROOT / "paper"
PDF = ROOT / "output/pdf/abel-mainline-a4.pdf"


def record(path: Path, name: str) -> None:
    print(sha256(path.read_bytes()).hexdigest(), " " + name)


def fingerprint(build: Path) -> None:
    build = build.resolve(strict=True)
    if not build.is_relative_to(ROOT):
        raise ValueError("the recorder must come from a build in this tree")
    lines = (build / "main.fls").read_text(encoding="utf-8").splitlines()
    if not lines or lines[0] != "PWD " + str(PAPER):
        raise ValueError("rebuild with make pdf in this tree")
    inputs = {(PAPER / l[6:]).resolve(strict=True) for l in lines if l.startswith("INPUT ")}
    outputs = {(PAPER / l[7:]).resolve(strict=True) for l in lines if l.startswith("OUTPUT ")}
    generated = {build / ("main." + suffix) for suffix in ("aux", "out")}
    if outputs != generated | {build / "main.pdf", build / "main.log"}:
        raise ValueError("unexpected paths written in final pass")
    local = {f for f in inputs if f.is_relative_to(ROOT)}
    sources = set(PAPER.glob("*.tex")) | set((ROOT / "figures").glob("*.tex"))
    if local != sources | generated:
        raise ValueError("unconsumed sources or unlisted project inputs")
    if PDF.read_bytes() != (build / "main.pdf").read_bytes():
        raise ValueError("built and deposited PDFs differ")
    external = {f for f in inputs - local if f.suffix != ".cnf"}
    if any(n > 1 for n in Counter(f.name for f in external).values()):
        raise ValueError("nonunique external basenames")
    print(f"{len(sources)} project sources, {len(generated)} auxiliary inputs, "
          f"{len(external)} external files excluding site configuration")
    for name in ("pdflatex", "latexmk"):
        program = which(name)
        if program is None:
            raise FileNotFoundError(name)
        record(Path(program), "tool/" + name)
    for path in sorted(external, key=lambda f: f.name):
        record(path, "tex/" + path.name)
    for path in sorted(sources):
        record(path, path.relative_to(ROOT).as_posix())
    record(PDF, PDF.relative_to(ROOT).as_posix())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("build", type=Path, nargs="?", default=ROOT / ".work/build")
    fingerprint(parser.parse_args().build)
