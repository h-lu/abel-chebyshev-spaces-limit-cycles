"""Expand the manuscript and its TikZ input, retaining an exact line map."""
from __future__ import annotations

import argparse
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
PAPER = ROOT / "paper"
SOURCE = ROOT / "output/tex/abel-mainline-a4.tex"
MAP = ROOT / "notes/SOURCE-LINES.tsv"
INPUT = re.compile(r"\\input\{([^}]+)\}%?")


def expand() -> tuple[str, str]:
    used = set()
    allowed = set(PAPER.glob("*.tex")) | set((ROOT / "figures").glob("*.tex"))
    lines = []
    blocks = []

    def add(file):
        if file not in allowed or file in used or file.is_symlink():
            raise ValueError(f"unknown or repeated input {file.name}")
        used.add(file)
        name = file.relative_to(ROOT).as_posix()
        for line_no, line in enumerate(file.read_text(encoding="utf-8").splitlines(), 1):
            match = INPUT.fullmatch(line.strip())
            if match:
                add((PAPER / (match[1] + ".tex")).resolve(strict=True))
                continue
            if r"\input" in line or r"\include{" in line:
                raise ValueError("unexpected inclusion syntax")
            lines.append(line)
            if blocks and blocks[-1][2] == name and blocks[-1][4] == line_no - 1:
                blocks[-1][1] = len(lines)
                blocks[-1][4] = line_no
            else:
                blocks.append([len(lines), len(lines), name, line_no, line_no])

    add(PAPER / "main.tex")
    if allowed != used:
        raise ValueError("project input missing from one-file edition")
    tab = ["first\tlast\tsource\tfrom\tthrough"]
    tab.extend("\t".join(map(str, block)) for block in blocks)
    return "\n".join(lines) + "\n", "\n".join(tab) + "\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="deposit derived sources")
    options = parser.parse_args()
    for path, value in zip((SOURCE, MAP), expand(), strict=True):
        if options.write:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(value.encode("utf-8"))
        if path.read_bytes() != value.encode("utf-8"):
            raise ValueError(f"stale file {path.name}")
        print(f"{path.relative_to(ROOT)} matches the project sources")
