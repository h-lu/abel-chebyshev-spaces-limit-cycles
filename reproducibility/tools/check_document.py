"""Check the local TeX build and the deposited PDF. No network or mathematics."""
from __future__ import annotations

import argparse
import subprocess
import xml.etree.ElementTree as ET
from collections import Counter
from hashlib import sha256
from pathlib import Path
import re
from urllib.parse import urlsplit

import pypdf

ROOT = Path(__file__).resolve().parents[1]
PAPER = ROOT / "paper"
PDF = ROOT / "output/pdf/abel-mainline-a4.pdf"
TITLE = "Limit cycles of Abel equations in Chebyshev spaces of dimension four and higher"
AI = "OpenAI Codex (GPT-6.3 Astra) was used extensively to assist in developing and checking mathematical arguments, searching the literature, preparing and revising the manuscript, and preparing and running reproducible computational materials. The mathematical conclusions are based on the arguments presented in the paper. The author takes responsibility for the manuscript."
THEOREMS = ("thm:finite", "thm:infinite", "thm:halfopen")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def tex(build, write_map):
    master = (PAPER / "main.tex").read_text(encoding="utf-8")
    actual_ai = master.split(r"\section*{Acknowledgment of AI assistance}", 1)[1].split(
        r"\input{references}", 1)[0]
    require(" ".join(actual_ai.split()) == AI, "AI assistance statement")
    title = re.search(r"\\title\[([^]]+)\]\{([^}]+)\}", master)
    require(title and title[1] == "Abel equations in Chebyshev spaces" and
            " ".join(title[2].split()) == TITLE, "source title")
    parts = re.findall(r"\\input\{([^}]+)\}", master)
    paths = [PAPER / (part + ".tex") for part in parts]
    require(len(parts) == len(set(parts)) and
            set(paths) | {PAPER / "main.tex"} == set(PAPER.glob("*.tex")), "part inventory")
    body = "\n".join(f.read_text(encoding="utf-8") for f in paths)
    require(re.findall(r"\\input\{([^}]+)\}", body) == ["../figures/matching"],
            "figure inclusion")
    abstracts = re.findall(r"\\begin\{abstract\}(.*?)\\end\{abstract\}", body, re.S)
    require(len(abstracts) == 1 and len(abstracts[0].split()) <= 150, "abstract")
    print(f"1 master, {len(parts)} parts, 1 vector figure")
    print(f"Abstract length by whitespace {len(abstracts[0].split())} words")
    levels = Counter(re.findall(r"\\(section|subsection)\{", body))
    first = re.findall(r"\\(?:sub)?section\{[^}\n]+\}(?:\s*\\label\{[^}]+\})?\s*(\S)", body)
    require(len(first) == sum(levels.values()) and all(c.isalpha() for c in first),
            "section openings")
    print(f"{levels['section']} sections, {levels['subsection']} subsections, all open with prose")
    aux = (build / "main.aux").read_text(encoding="utf-8")
    # amsmath wraps the printed value of an explicit \tag in one more brace pair.
    raw = re.findall(
        r"^\\newlabel\{([^}]+)\}\{\{(\{[^{}]+\}|[^{}]*)\}\{(\d+)\}\{.*?\}\{([^}]+)\}\{\}\}",
        aux, re.M)
    records = [(key, number.strip("{}"), page, target)
               for key, number, page, target in raw]
    labels = re.findall(r"\\label\{([^}]+)\}", body)
    refs = re.findall(r"\\(?:eqref|ref)\{([^}]+)\}", body)
    require(len(labels) == len(set(labels)) and
            sorted(labels) == sorted(r[0] for r in records), "compiled labels")
    require(set(refs) <= set(labels), "undefined references")
    print(f"{len(labels)} unique labels in TeX and aux, {len(refs)} resolved references")
    values = {key: value for key, value, _, _ in records}
    require([values[key] for key in ("eq:sqrtlimit", "eq:joint", "eq:middlegap")]
            == ["6.4", "6.4a", "6.5"], "numbering of the joint conditions")
    require(len(values) == 70 and [values[key] for key in (
        "cor:dimension", "eq:contour", "eq:rodrigues")] == ["3.3", "4.11a", "5.9a"],
        "unexpected numbering")
    flat = ROOT / "output/tex/abel-mainline-a4.tex"
    locations = {key: n for n, line in enumerate(flat.read_text(encoding="utf-8").splitlines(), 1)
                 for key in re.findall(r"\\label\{([^}]+)\}", line)}
    require(locations.keys() == values.keys(), "one-file label inventory")
    rows = ["label\tnumber\tpage\tdestination\tone_file_line"]
    rows.extend("\t".join((*row, str(locations[row[0]]))) for row in records)
    contents = ("\n".join(rows) + "\n").encode("utf-8")
    table = ROOT / "notes/NUMBERING.tsv"
    if write_map:
        table.write_bytes(contents)
    require(table.read_bytes() == contents, "navigation table")
    print("Navigation table agrees with compiled numbers, destinations and source lines")
    for key, letter in zip(THEOREMS, "ABC", strict=True):
        require(values[key] == letter, f"incorrect theorem {key}")
        require(body.count(r"\begin{proof}[Proof of Theorem~\ref{" + key + "}]") == 1,
                f"proof heading for {letter}")
    print("A, B and C have matching theorem and proof headings")
    bib = re.findall(r"\\bibitem\{([^}]+)\}", body)
    citations = re.findall(r"\\cite(?:\[[^\]]*?\])?\{([^}]+)\}", body)
    keys = {key.strip() for group in citations for key in group.split(",")}
    require(len(bib) == len(set(bib)) and keys == set(bib), "bibliography keys")
    require(sorted(bib) == sorted(re.findall(r"\\bibcite\{([^}]+)\}", aux)),
            "compiled bibliography")
    print(f"{len(citations)} citations for {len(bib)} references, all matched")
    urls = set(re.findall(r"\\href\{([^}]+)\}", body))
    log = (build / "main.log").read_text(encoding="utf-8", errors="replace")
    require(not re.search(r"Warning|warning |Undefined|Overfull|Underfull|^!|Missing character",
                          log, re.M), "TeX log diagnostics")
    print("Final TeX log free of warnings, missing glyphs and overfull or underfull boxes")
    require(master.splitlines()[0] == r"\documentclass[11pt,a4paper,reqno]{amsart}"
            and master.splitlines()[2] ==
            r"\usepackage[a4paper,left=28mm,right=28mm,top=25mm,bottom=25mm]{geometry}",
            "class or A4 layout")
    parts = re.findall(r"^\* [hv]-part:.*?=\((.*?)\)$", log, re.M)
    widths = [float(x.strip().removesuffix("pt")) * 25.4 / 72.27
              for part in parts for x in part.split(",")]
    require(len(widths) == 6 and all(abs(x-y) < 0.001 for x, y in
            zip(widths, (28, 154, 28, 25, 247, 25), strict=True)), "body geometry")
    print("11pt amsart, body layout in mm (left, width, right, top, height, bottom)",
          " ".join(f"{x:.3f}" for x in widths))
    destinations = {key: target for key, _, _, target in records}
    internal = Counter(destinations[key] for key in refs)
    internal.update("cite." + key for key in citations)
    return records, urls, sum(levels.values()) + 2, internal


def flatten(outline):
    for item in outline:
        if isinstance(item, list):
            yield from flatten(item)
        else:
            yield item


def diagram(page):
    drawing = (ROOT / "figures/matching.tex").read_text(encoding="utf-8")
    arrows = re.findall(r"\\draw\[(\w+)\] \((\w+)\) -- node\[map\] "
                        r"\{\$Y_([LR])\$\} \((\w+)\);", drawing)
    require(arrows == [("backward", "OM", "L", "OL"), ("forward", "OM", "R", "OR"),
                       ("forward", "IL", "L", "IM"), ("backward", "IR", "R", "IM")],
            "directions and labels of the four maps")
    lines = re.sub(r"\s+", "", page.extract_text())
    require("OutwardYL(h)hYR(h)" in lines and "InwardhYL(h)=YR(k)k" in lines,
            "diagram labels in final page")
    operations = page.get_contents().operations
    strokes = [tuple(float(x) for x in args) for args, op in operations if op == b"RG"]
    dashes = sum(1 for args, op in operations if op == b"d" and args[0])
    require(len(strokes) == 4 and len(set(strokes)) == 2 and
            strokes[0] == strokes[3] and strokes[1] == strokes[2] and dashes == 2,
            "diagram vector strokes")
    print("Four directed map labels match, two stroke colors and two dashed paths")


def poppler():
    """Inspect the unfiltered extraction, including all 20 page boundaries."""
    def read(option):
        proc = subprocess.run(["pdftotext", option, str(PDF), "-"], capture_output=True, check=True)
        require(not proc.stderr, "Poppler diagnostic")
        return proc.stdout.decode("utf-8", "strict")

    for option in ("-raw", "-layout"):
        pages = read(option).split("\f")
        require(len(pages) == 21 and not pages.pop(), "text pages")
        require(all(p.strip() and not re.search(r"[\x00-\x08\x0b-\x0c\x0e-\x1f\x7f\ufffd]", p)
                    for p in pages), "raw text controls")
    normal = lambda s: " ".join(s.split())
    require(normal(pages[0]).startswith(TITLE.upper() + " HAIBO LU"), "printed title")
    require(all("ABEL EQUATIONS IN CHEBYSHEV SPACES" in normal(pages[i].splitlines()[0])
                for i in range(2, 20, 2)), "odd running heads")
    require(all("HAIBO LU" in normal(pages[i].splitlines()[0]) for i in range(1, 20, 2)),
            "even running heads")
    require("Definition 1.1." in pages[0] and "(ET)" in pages[0] and "(ECT)" in pages[0],
            "definition not together on page 1")
    for page, text in ((2, "Theorem A."), (3, "Theorem B."), (3, "Theorem C."),
                       (7, "Corollary 3.3."), (10, "(4.11a)"), (14, "(5.9a)"),
                       (15, "(6.1)"), (17, "(6.4)"), (18, "(6.4a)"), (19, "(6.5)")):
        require(text in normal(pages[page-1]), f"expected {text} on page {page}")
    last = re.sub(r"-\s*\n\s*(?=[a-z])", "", pages[-1])
    require(AI in normal(last) and "Shanghai Institute of Technology, Shanghai, China" in normal(last),
            "printed acknowledgment or affiliation")
    print("Printed title, running heads, author, affiliation and complete AI paragraph match")
    print("ET and ECT together on p. 1, A on p. 2, B and C on p. 3, Corollary 3.3 on p. 7")
    print("20 unfiltered Poppler pages in raw and layout modes, no invalid characters")
    for option in ("-bbox", "-bbox-layout"):
        parsed = ET.fromstring(read(option))
        boxes = parsed.findall(".//{*}page")
        require(len(boxes) == 20, "wrong page count in XML")
        count = 0
        for num, page in enumerate(boxes, 1):
            words = page.findall(".//{*}word")
            require(len(words) > 100, f"missing text on page {num}")
            for word in words:
                x1, y1, x2, y2 = [float(word.attrib[k]) for k in ("xMin", "yMin", "xMax", "yMax")]
                require(0 <= x1 <= x2 <= 595.28 and 0 <= y1 <= y2 <= 841.90,
                        f"word outside A4 page {num}")
            count += len(words)
        print(f"Unfiltered {option} parsed as XML, {count} word boxes in page bounds")


def document(build, records, urls, expected_outline, expected_links):
    require(PDF.read_bytes() == (build / "main.pdf").read_bytes(), "different PDFs")
    pdf = pypdf.PdfReader(PDF, strict=True)
    require(pdf.metadata.title == TITLE and pdf.metadata.author == "Haibo Lu", "metadata")
    root = pdf.root_object
    require(not pdf.is_encrypted and not pdf.attachments and "/AA" not in root and
            "/JavaScript" not in root.get("/Names", {}), "catalog")
    pages = len(pdf.pages)
    named = pdf.named_destinations
    outline = list(flatten(pdf.outline))
    require(len(outline) == expected_outline, "outline length")
    for dest in list(named.values()) + outline:
        require(0 <= pdf.get_destination_page_number(dest) < pages, "invalid destination")
    for key, _, page, target in records:
        require(target in named and pdf.get_destination_page_number(named[target]) + 1 == int(page),
                f"label on unexpected page: {key}")
    print(f"pypdf {pypdf.__version__}, strict read, title and author match")
    print(f"{len(outline)} bookmarks, {len(named)} named destinations, all label pages match")
    links = Counter()
    targets = Counter()
    uri_set = set()
    fonts = set()
    require(len(pdf.pages) == 20, "pagination of deposited revision")
    for page in pdf.pages:
        for box in (page.mediabox, page.cropbox):
            require(abs(float(box.width) - 595.276) < 0.01 and
                    abs(float(box.height) - 841.89) < 0.01 and page.rotation == 0, "A4 page")
        resources = page["/Resources"]
        require(not resources.get("/XObject", {}), "unexpected external graphics object")
        for ref in resources["/Font"].values():
            font = ref.get_object()
            descriptor = font["/FontDescriptor"]
            require(font["/Subtype"] == "/Type1" and "/FontFile" in descriptor, "font embedding")
            require("/ToUnicode" in font, "font without Unicode map")
            fonts.add(ref.idnum)
        for ref in page.get("/Annots", []):
            link = ref.get_object()
            require(link["/Subtype"] == "/Link" and "/AA" not in link, "annotation")
            action = link["/A"]
            kind = action["/S"]
            links[kind] += 1
            if kind == "/GoTo":
                require(action["/D"] in named, "unresolved link")
                targets[action["/D"]] += 1
            else:
                require(kind == "/URI", "unexpected action")
                uri = action["/URI"]
                target = urlsplit(uri)
                require(target.scheme == "https" and target.hostname in {"arxiv.org", "doi.org"},
                        "unexpected external URI")
                uri_set.add(uri)
    require(uri_set == urls, "PDF and source URLs differ")
    require(expected_links == targets, "source and PDF link target counts differ")
    print(f"{pages} A4 media and crop boxes, {len(fonts)} embedded Type 1 font objects")
    print(f"{links['/GoTo']} internal links matched by destination, {len(uri_set)} HTTPS destinations")
    print("External destinations checked against source text only")
    index = pdf.get_destination_page_number(named["figure.1"])
    require(index == 3, "figure location")
    print(f"Figure 1 on page {index+1}, no raster or external graphics objects")
    diagram(pdf.pages[index])
    poppler()
    print("PDF SHA256", sha256(PDF.read_bytes()).hexdigest())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("build", type=Path, nargs="?", default=ROOT / ".work/build")
    parser.add_argument("--write-map", action="store_true", help="regenerate notes/NUMBERING.tsv")
    args = parser.parse_args()
    directory = args.build.resolve(strict=True)
    require(directory.is_relative_to(ROOT), "build outside project")
    document(directory, *tex(directory, args.write_map))
