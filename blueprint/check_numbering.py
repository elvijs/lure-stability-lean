"""Check that the built web blueprint numbers every entry as the thesis does.

An entry labelled `kind:N`, with N a thesis number such as 3.2.8 or A.1.3, must be shown
as number N, in the environment that `kind` names. The labelled numbers must be exactly the
numbered items of Part I (Chapters 2-5) and Appendix A.1, whose counts per section are
below. Entries with other labels hold what the thesis does not number and must be in
Chapter 1, which has no thesis items.

Usage: python3 blueprint/check_numbering.py blueprint/web
"""
import re
import sys
from pathlib import Path

ITEMS_PER_SECTION = {
    "2.1": 2, "2.2": 10, "2.3": 1, "2.4": 2,
    "3.1": 5, "3.2": 19,
    "4.1": 2, "4.2": 9, "4.3": 2,
    "5.1": 15, "5.2": 4, "5.3": 5, "5.4": 3, "5.5": 5,
    "A.1": 3,
}
ENVIRONMENTS = {
    "def": "definition", "lem": "lemma", "prop": "proposition",
    "thm": "theorem", "cor": "corollary", "ex": "example",
}
ENTRY = re.compile(
    r'<div class="(\w+)_thmwrapper[^"]*" id="([^"]+)">\s*'
    r'<div class="\1_thmheading">\s*<span class="\1_thmcaption">[^<]*</span>\s*'
    r'<span class="\1_thmlabel">([^<]*)</span>'
)
THESIS_NUMBER = re.compile(r"^(\d+|A)\.\d+\.\d+$")


def entries(web_dir):
    """Map each entry's label to its environment and displayed number."""
    found = {}
    for page in sorted(Path(web_dir).glob("*.html")):
        for env, label, number in ENTRY.findall(page.read_text(encoding="utf-8")):
            found.setdefault(label, (env, number.strip()))
    return found


def problems(found):
    """List every way in which the entries differ from the thesis numbering."""
    issues = []
    numbered = set()
    for label, (env, shown) in sorted(found.items()):
        kind, _, tail = label.partition(":")
        if ENVIRONMENTS.get(kind) != env:
            issues.append(f"{label}: prefix '{kind}' does not match environment '{env}'")
        if THESIS_NUMBER.match(tail):
            numbered.add(tail)
            if shown != tail:
                issues.append(f"{label}: shown as {shown}")
        elif not shown.startswith("1."):
            issues.append(f"{label}: unnumbered in the thesis but shown as {shown}, outside Chapter 1")
    expected = {f"{section}.{i}" for section, count in ITEMS_PER_SECTION.items()
                for i in range(1, count + 1)}
    issues += [f"missing thesis item {n}" for n in sorted(expected - numbered)]
    issues += [f"unexpected thesis number {n}" for n in sorted(numbered - expected)]
    return issues


def main():
    found = entries(sys.argv[1])
    if not found:
        sys.exit(f"no blueprint entries in {sys.argv[1]}")
    issues = problems(found)
    for issue in issues:
        print(issue)
    if issues:
        sys.exit(1)
    print(f"{len(found)} entries, numbered as in the thesis")


if __name__ == "__main__":
    main()
