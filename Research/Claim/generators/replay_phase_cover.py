# Adapted from the Apache-2.0 CFM Four phase cover by Keaton Coletti and Pawel Kalczynski.
"""Replay the full split tree with rational signed Bernstein coefficient bounds."""

import argparse
from fractions import Fraction as F
from itertools import product
from pathlib import Path

BOUND = F("2.549373")
CENTER = tuple(map(F, ('-0.18011874', '-0.38799557', '0.51029746', '0.57220281', '0.25247122')))
RADIUS = F(".004")
CONTACTS = (F("0.15679283"), 1/F("0.21202348"), 1/F("-0.37398838"), 1/F("-0.77705082"), F("-0.60607241"), F("-0.26208432"))


def chart(lo, hi):
    denominator = 1 + lo*hi
    assert denominator > 0
    return (1-lo*hi)/denominator, (lo+hi)/denominator


def sample(z):
    u, v = chart(z, z)
    cos, sin = u, v
    modes = []
    for k in range(2, 7):
        cos, sin = u*cos-v*sin, v*cos+u*sin
        modes.append((cos, -sin) if k == 3 else (sin, cos))
    return v, modes


def replay(rows, box, depth, flip4, flip5, flip6, times):
    index, sign = next(rows)
    if index == -2:
        assert sign == 0
        axis = depth % 5
        lo, hi = box[axis]
        mid = (lo+hi)/2
        low = box[:axis] + ((lo, mid),) + box[axis+1:]
        high = box[:axis] + ((mid, hi),) + box[axis+1:]
        a, b, count = replay(rows, low, depth+1, flip4, flip5, flip6, times)
        c, d, other = replay(rows, high, depth+1, flip4, flip5, flip6, times)
        return a+c, b+d, 1+count+other
    if index == -1:
        assert sign == 0 and (flip4, flip5, flip6) == (1, -1, 1)
        assert all(c-RADIUS <= lo <= hi <= c+RADIUS for c, (lo, hi) in zip(CENTER, box))
        return 0, 1, 1
    assert 0 <= index < len(times) and sign in (-1, 1)
    base, modes = times[index]
    lower = sign*base
    for (a, b), (lo, hi), flip in zip(modes, box, (1, 1, flip4, flip5, flip6)):
        controls = (chart(lo, lo), chart(lo, hi), chart(hi, hi))
        lower += min(sign*flip*(a*c + b*s) for c, s in controls)
    assert lower > BOUND, (box, index, sign, lower-BOUND)
    return 1, 0, 1


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("tree", type=Path)
    parser.add_argument("--grid", type=int, default=192)
    args = parser.parse_args()
    g = args.grid
    times = [sample(z) for z in (*CONTACTS, *(F(k,g) for k in range(-g,g+1)),
                               *(F(g,k) for k in range(1-g,g) if k))]
    with args.tree.open() as tree:
        rows = (tuple(map(int, line.split())) for line in tree)
        for flip4, flip5, flip6 in product((-1, 1), repeat=3):
            observed4, observed5, observed6, count = next(rows)
            assert (observed4, observed5, observed6) == (flip4, flip5, flip6)
            witnesses, local, nodes = replay(rows, ((F(-1), F(1)),)*5, 0, flip4, flip5, flip6, times)
            assert nodes == count
            print(flip4, flip5, flip6, "witnesses", witnesses, "local", local, "nodes", nodes)
        assert next(rows, None) is None


if __name__ == "__main__":
    main()
