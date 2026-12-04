"""Render the blueprint's dependency graph as a static PNG, coloured by chapter.

The web blueprint draws its graph in the browser from a Graphviz description embedded in
dep_graph_document.html. This script takes the same nodes and edges, lays them out from left
to right with one colour per chapter and a legend, and runs Graphviz's `dot` on the result.
Like the web graph, it omits arrows that other arrows imply.

Usage: python3 blueprint/render_dependency_graph.py blueprint/web OUTPUT.png
"""
import re
import subprocess
import sys
from pathlib import Path

COLOURS = {"1": "#e0e0e0", "2": "#bbdefb", "3": "#c8e6c9", "4": "#ffe0b2", "5": "#f8bbd0",
           "A": "#d1c4e9"}
CHAPTERS = {"1": "Ch. 1 Without thesis number", "2": "Ch. 2 Preliminaries",
            "3": "Ch. 3 Output feedback", "4": "Ch. 4 Absolute stability", "5": "Ch. 5 ISS",
            "A": "App. A.1"}
SHORT_NAMES = {"comparison-functions": "K, K∞, KL", "kinf-equivalence": "K∞-equivalence"}


def chapter(label):
    """The chapter of a node: the head of its thesis number, or 1 if it has none."""
    head = label.split(".")[0]
    return head if re.fullmatch(r"\d|A", head) else "1"


def graph_source(web_dir):
    """Read the nodes and edges of the dependency graph from the built web blueprint."""
    page = (Path(web_dir) / "dep_graph_document.html").read_text(encoding="utf-8")
    dot = re.search(r"renderDot\(`(strict digraph.*?)`\)", page, re.S).group(1)
    nodes = re.findall(r'"([a-z]+:[^"]+)"\s*\[[^\]]*?label="([^"]+)"[^\]]*?shape=(\w+)', dot)
    edges = re.findall(r'"([^"]+)" -> "([^"]+)"(\s*\[style=dashed\])?', dot)
    return nodes, edges


def render(nodes, edges):
    """Write a Graphviz description of the coloured graph and its legend."""
    lines = [
        "digraph G {",
        'graph [rankdir=LR, fontname="Helvetica", nodesep=0.12, ranksep=0.9];',
        'node [fontname="Helvetica", fontsize=13, style=filled, height=0.32, margin="0.06,0.03"];',
        'edge [arrowsize=0.5, color="#666666", penwidth=0.8];',
    ]
    for node, label, shape in nodes:
        name = SHORT_NAMES.get(label, label.replace("-", " "))
        shape = "box" if shape == "box" else "ellipse"
        lines.append(f'"{node}" [label="{name}", shape={shape}, fillcolor="{COLOURS[chapter(label)]}"];')
    for source, target, dashed in edges:
        lines.append(f'"{source}" -> "{target}"' + (" [style=dashed]" if dashed else "") + ";")
    lines.append('subgraph cluster_legend { label="Legend"; style=rounded; color="#999999";')
    for key, title in CHAPTERS.items():
        lines.append(f'"legend {key}" [label="{title}", shape=box, fillcolor="{COLOURS[key]}"];')
    lines += [
        '"legend box" [label="box: definition", shape=box, fillcolor=white];',
        '"legend ellipse" [label="ellipse: result", shape=ellipse, fillcolor=white];',
        '"legend dashed" [label="dashed: needed to state", shape=plaintext, style=""];',
        '"legend solid" [label="solid: used in a proof", shape=plaintext, style=""];',
        "}",
        "}",
    ]
    return "\n".join(lines)


def main():
    web_dir, output = sys.argv[1], sys.argv[2]
    nodes, edges = graph_source(web_dir)
    if not nodes:
        sys.exit(f"no graph nodes found in {web_dir}")
    subprocess.run(["dot", "-Tpng", "-Gdpi=96", "-o", output], input=render(nodes, edges),
                   text=True, check=True)
    print(f"{len(nodes)} nodes and {len(edges)} edges drawn to {output}")


if __name__ == "__main__":
    main()
