# Adapted from Apache-2.0 CFM Four code by Keaton Coletti and Pawel Kalczynski.
"""Emit Lean certificate chunks from the exact rational phase-cover tree."""

import argparse
from contextlib import redirect_stdout
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product
from io import StringIO
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))

from replay_phase_cover import CONTACTS, replay, sample


@dataclass
class Tree:
    index: int
    sign: int
    low: "Tree | None" = None
    high: "Tree | None" = None
    leaves: int = 1


def parse(rows):
    index, sign = next(rows)
    if index != -2:
        return Tree(index, sign)
    low, high = parse(rows), parse(rows)
    return Tree(index, sign, low, high, low.leaves + high.leaves)


def rat(value):
    if value.denominator == 1:
        return f"({value.numerator})"
    return f"({value.numerator} / {value.denominator})"


def box_literal(box):
    return "(⟨" + ", ".join(rat(value) for interval in box for value in interval) + "⟩ : Box)"


def flag(value):
    return str(value).lower()


def split(box, axis):
    lo, hi = box[axis]
    mid = (lo + hi) / 2
    return (
        box[:axis] + ((lo, mid),) + box[axis+1:],
        box[:axis] + ((mid, hi),) + box[axis+1:],
    )


def format_tree(tree, times, depth=2):
    indent = " " * depth
    if tree.index == -1:
        return indent + "Tree.localLeaf"
    if tree.index >= 0:
        return indent + f"(Tree.witness {rat(times[tree.index])} {flag(tree.sign == -1)})"
    return (
        indent + "(Tree.split\n" + format_tree(tree.low, times, depth + 2) + "\n"
        + format_tree(tree.high, times, depth + 2) + ")"
    )


def emit(tree, times, flips, box, axis, budget, name):
    flip = " ".join(flag(s == -1) for s in flips)
    b = box_literal(box)
    if tree.leaves <= budget:
        print(f"private def {name}Tree : Tree :=\n" + format_tree(tree, times))
        print(f"""
private theorem {name} : Exterior {flip} {b} :=
  check_sound {flip} {b} {axis} {name}Tree (by decide +kernel)
""")
        return
    low, high = split(box, axis)
    emit(tree.low, times, flips, low, (axis + 1) % 5, budget, name + "L")
    emit(tree.high, times, flips, high, (axis + 1) % 5, budget, name + "R")
    print(f"""
private theorem {name} : Exterior {flip} {b} := by
  have hl : left {b} {axis} = {box_literal(low)} := by decide +kernel
  have hr : right {b} {axis} = {box_literal(high)} := by decide +kernel
  exact exterior_split {flip} {b} {axis} (hl.symm ▸ {name}L) (hr.symm ▸ {name}R)
""")


def emit_module_tree(tree, times, flips, box, axis, budget, name, modules):
    """Keep arithmetic checks in independently buildable modules."""
    if tree.leaves <= 600:
        part = min(modules, key=lambda part: part[0])
        part[0] += tree.leaves
        with redirect_stdout(part[1]):
            emit(tree, times, flips, box, axis, budget, name)
            print(f"public theorem {name}_checked : Exterior "
                  f"{' '.join(flag(s == -1) for s in flips)} {box_literal(box)} := {name}")
        print(f"private theorem {name} : Exterior "
              f"{' '.join(flag(s == -1) for s in flips)} {box_literal(box)} := {name}_checked")
        return
    low, high = split(box, axis)
    emit_module_tree(tree.low, times, flips, low, (axis + 1) % 5,
                     budget, name + "L", modules)
    emit_module_tree(tree.high, times, flips, high, (axis + 1) % 5,
                     budget, name + "R", modules)
    flip = " ".join(flag(s == -1) for s in flips)
    b = box_literal(box)
    print(f"""
private theorem {name} : Exterior {flip} {b} := by
  have hl : left {b} {axis} = {box_literal(low)} := by decide +kernel
  have hr : right {b} {axis} = {box_literal(high)} := by decide +kernel
  exact exterior_split {flip} {b} {axis} (hl.symm ▸ {name}L) (hr.symm ▸ {name}R)
""")

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("tree", type=Path)
    parser.add_argument("--grid", type=int, default=192)
    parser.add_argument("--budget", type=int, default=48)
    parser.add_argument("--max-subtree-leaves", type=int,
                        help="Emit a subtree of the first chart with at most this many leaves")
    parser.add_argument("--module-dir", type=Path)
    parser.add_argument("--parts", type=int, default=128)
    args = parser.parse_args()
    g = args.grid
    times = (*CONTACTS, *(F(k, g) for k in range(-g, g + 1)),
             *(F(g, k) for k in range(1 - g, g) if k))
    time_samples = [sample(z) for z in times]
    unit = ((F(-1), F(1)),) * 5
    rows = iter(tuple(map(int, line.split())) for line in args.tree.read_text().splitlines())
    aggregate = StringIO()
    modules = [[0, StringIO()] for _ in range(args.parts)]
    if args.module_dir is not None:
        args.module_dir.mkdir(parents=True, exist_ok=True)
    with redirect_stdout(aggregate):
        print("set_option linter.mathlibStandardSet false\nset_option Elab.async false\n\n"
              "namespace CFM.Six.PhaseCover\n")
        for i, flips in enumerate(product((-1, 1), repeat=3)):
            first, second, third, count = next(rows)
            assert (first, second, third) == flips
            stream = [next(rows) for _ in range(count)]
            witnesses, local, nodes = replay(iter(stream), unit, 0, *flips, time_samples)
            assert nodes == count
            tree = parse(iter(stream))
            assert tree.leaves == witnesses + local
            box, axis = unit, 0
            if args.max_subtree_leaves is not None:
                while tree.leaves > args.max_subtree_leaves:
                    low, high = split(box, axis)
                    if tree.low.leaves >= tree.high.leaves:
                        tree, box = tree.low, low
                    else:
                        tree, box = tree.high, high
                    axis = (axis + 1) % 5
            print(f"-- Cover {i}: {tree.leaves} leaves.")
            if args.module_dir is None:
                emit(tree, times, flips, box, axis, args.budget, f"cover{i}")
            else:
                emit_module_tree(tree, times, flips, box, axis, args.budget,
                                 f"cover{i}", modules)
                if args.max_subtree_leaves is None:
                    flags = " ".join(flag(s == -1) for s in flips)
                    print(f"public theorem cover{i}_unit : Exterior {flags} unit := cover{i}\n")
            if args.max_subtree_leaves is not None:
                break
        if args.max_subtree_leaves is None:
            assert next(rows, None) is None
        print("end CFM.Six.PhaseCover")
    if args.module_dir is None:
        print("import MathResearch.CFM6.Cover\n")
        print(aggregate.getvalue(), end="")
    else:
        imports = []
        for i, (leaves, body) in enumerate(modules):
            if not leaves:
                continue
            name = f"CoverPart{i}"
            imports.append(f"MathResearch.CFM6.{name}")
            (args.module_dir / f"{name}.lean").write_text(
                "module\n\npublic import MathResearch.CFM6.Cover\n\n"
                "/-! Exact rational witness certificates for part of the phase cover. -/\n\n"
                "set_option linter.mathlibStandardSet false\nset_option Elab.async false\n\nnamespace CFM.Six.PhaseCover\n\n"
                + body.getvalue() + "\nend CFM.Six.PhaseCover\n"
            )
        header = '/-\nCopyright (c) 2026 Keaton Coletti and Pawel Kalczynski. All rights reserved.\nReleased under Apache 2.0 license as described in the file LICENSE.\nAuthors: Keaton Coletti, Pawel Kalczynski\n-/\n' + "module\n\n" + "".join(f"public import {name}\n" for name in imports)
        (args.module_dir / "CoverData.lean").write_text(header + "\n/-! Assembly of the exact rational phase-cover certificates. -/\n\n"
            + aggregate.getvalue())


if __name__ == "__main__":
    main()
