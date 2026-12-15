"""Check repository-local Markdown links without network access.

Run python tools/check_doc_links.py [README.md docs/README.md ...].
By default Git supplies tracked and new non-ignored Markdown files. The
default scan skips one frozen copy whose relative link refers to its original
directory. An explicit file list checks even that copy.

Covers the repository's inline links, images, reference definitions, ATX
headings and explicit HTML anchors. Fragments in non-Markdown files are left
to their viewers. Use simple link destinations on a single line.
"""
import argparse
from functools import cache
from html import unescape
from pathlib import Path
import re
import subprocess
import sys
from urllib.parse import unquote, urlsplit

ROOT = Path(__file__).resolve().parents[1]
SNAPSHOT = ROOT / "research/2026-10-27-population-step/inherited/sources.md"
FENCE = re.compile(r" {0,3}(`{3,}|~{3,})")
INLINE_CODE = re.compile(r"(`+).*?\1")
DESTINATION = re.compile(
    r"(?:\]\(\s*|^ {0,3}\[[^]]+\]:\s*)"    # Inline link or reference definition.
    r"(?:<([^>]+)>|((?:[^\s()]|\([^()\s]*\))+))"
)
ANCHOR = re.compile(r"""<a\b[^>]*\b(?:name|id)\s*=\s*["']([^"']+)["']""", re.I)


def documents():
    paths = subprocess.check_output(
        ["git", "ls-files", "-z", "--cached", "--others", "--exclude-standard", "*.md"],
        cwd=ROOT,
    ).decode().split("\0")
    for name in paths:
        path = ROOT / name
        if path == SNAPSHOT:
            print(f"Skipped frozen copy with original relative link: {name}")
        elif path.is_file():
            yield path


def prose(path):
    fence = ""
    for number, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        marker = FENCE.match(line)
        if fence:
            if marker and marker[1].startswith(fence) and not line[marker.end():].strip():
                fence = ""
        elif marker:
            fence = marker[1]
        else:
            yield number, line


def anchors(path):
    explicit = set()
    seen = set()
    for _, line in prose(path):
        explicit.update(ANCHOR.findall(INLINE_CODE.sub("", line)))
        heading = re.match(r" {0,3}#{1,6}\s+(.+)", line)
        if not heading:
            continue
        text = re.sub(r"\[([^]]*)\]\([^)]*\)", r"\1", heading[1])
        text = re.sub(r"</?a\b[^>]*>", "", text, flags=re.I)
        text = re.sub(r"\s+#+$", "", text.strip())
        base = re.sub(r"[^\w -]", "", unescape(text).lower()).replace(" ", "-")
        slug = base
        index = 0
        while slug in seen:
            index += 1
            slug = f"{base}-{index}"
        seen.add(slug)
    return seen | explicit


def check(root, sources):
    get_anchors = cache(anchors)
    count = 0
    errors = []
    for source in sources:
        for number, line in prose(source):
            line = INLINE_CODE.sub("", line)
            for match in DESTINATION.finditer(line):
                link = match[1] or match[2]
                url = urlsplit(link)
                if url.scheme or url.netloc:
                    continue
                count += 1
                path = unquote(url.path)
                base = root if path.startswith("/") else source.parent
                target = (base / path.lstrip("/")).resolve() if path else source
                if not target.is_relative_to(root) or not target.exists():
                    issue = "missing repository path"
                elif (url.fragment and target.suffix.lower() == ".md"
                      and unquote(url.fragment) not in get_anchors(target)):
                    issue = "missing anchor"
                else:
                    continue
                errors.append(f"{source.relative_to(root)}:{number}: {issue}: {link}")
    return count, errors


def main():
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("files", nargs="*", type=Path)
    args = parser.parse_args()
    sources = [p.resolve() for p in args.files] or list(documents())
    for source in sources:
        if not source.resolve().is_relative_to(ROOT) or not source.is_file():
            parser.error(f"Expected a file in this repository: {source}")
    count, errors = check(ROOT, sources)
    for error in errors:
        print(error, file=sys.stderr)
    print(f"Checked {count} local links in {len(sources)} Markdown files. {len(errors)} errors.")
    return int(bool(errors))


if __name__ == "__main__":
    sys.exit(main())
