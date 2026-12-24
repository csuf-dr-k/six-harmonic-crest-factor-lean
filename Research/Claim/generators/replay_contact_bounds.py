# Adapted from the Apache-2.0 CFM Five proof code by Keaton Coletti and Pawel Kalczynski.
"""Exact interval checks for contact quotients, omitted times and local secants."""

from fractions import Fraction as F
from math import floor, ceil
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))

from generate_contact_isolation import CENTER, RADIUS, SCALE
from replay_phase_cover import CENTER as PHASE_CENTER, RADIUS as PHASE_RADIUS


class Interval:
    def __init__(self, lo, hi=None):
        self.lo = F(lo)
        self.hi = F(lo if hi is None else hi)
        assert self.lo <= self.hi

    @staticmethod
    def make(value):
        return value if isinstance(value, Interval) else Interval(value)

    def __add__(self, other):
        other = self.make(other)
        return Interval(self.lo+other.lo, self.hi+other.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + -self.make(other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        other = self.make(other)
        products = [a*b for a in (self.lo, self.hi) for b in (other.lo, other.hi)]
        return Interval(min(products), max(products))

    __rmul__ = __mul__

    def reciprocal(self):
        assert self.lo*self.hi > 0
        return Interval(1/self.hi, 1/self.lo)

    def __truediv__(self, other):
        return self*self.make(other).reciprocal()

    def display(self):
        return float(self.lo), float(self.hi)


def add(left, right):
    return [a+b for a,b in zip(left+[0]*max(0,len(right)-len(left)),
                              right+[0]*max(0,len(left)-len(right)))]


def scale(coefficients, factor):
    return [factor*c for c in coefficients]


def multiply(left, right):
    result = [0]*(len(left)+len(right)-1)
    for i,a in enumerate(left):
        for j,b in enumerate(right):
            result[i+j] += a*b
    return result


def quotient(coefficients, root):
    result = [coefficients[-1]]
    for a in reversed(coefficients[1:-1]):
        result.append(a+root*result[-1])
    return result[::-1]


def residual(phases, m, roots, reciprocal, sign):
    den, u, v = [1,0,1], [-1,0,1] if reciprocal else [1,0,-1], [0,2]
    powers = [[1]]
    for _ in range(6):
        powers.append(multiply(powers[-1], den))
    cos, sin = [1], [0]
    result = scale(powers[6], m)
    for k, (c,s) in enumerate(phases, 1):
        cos, sin = add(multiply(u,cos),scale(multiply(v,sin),-1)), add(multiply(v,cos),multiply(u,sin))
        mode = add(scale(sin,c),scale(cos,s))
        result = add(result, scale(multiply(mode, powers[6-k]), -sign))
    for root in roots:
        result = quotient(quotient(result, root), root)
    return result


def determinant(matrix):
    if len(matrix) == 1:
        return matrix[0][0]
    return sum((-1)**j * a * determinant([row[:j]+row[j+1:] for row in matrix[1:]])
               for j, a in enumerate(matrix[0]))


def rounded(x, den=10**8):
    return Interval(F(floor(x.lo*den), den), F(ceil(x.hi*den), den))


def check_quotient(coefficients):
    """Cover the compact chart by dyadic intervals and bound the quotient by Horner."""
    coefficients = list(map(rounded, coefficients))
    levels = []
    def visit(l, h, depth):
        value = coefficients[-1]
        for c in reversed(coefficients[:-1]):
            value = value * Interval(l, h) + c
        if value.lo > 0:
            levels.append(depth)
            return
        assert depth < 18, (l, h, value.display())
        mid = (l+h)/2
        visit(l, mid, depth+1)
        visit(mid, h, depth+1)
    visit(F(-1), F(1), 0)
    print("quotient ascending intervals", [x.display() for x in coefficients])
    print("positive quotient leaves", len(levels), "max depth", max(levels))


def main():
    q = [Interval(c-r*RADIUS, c+r*RADIUS) for c,r in zip(CENTER,SCALE)]
    phases = [(1,0)] + list(zip(q[:10:2], q[1:10:2]))
    z1,w2,w3,w4,z5,z6,m = q[10:]
    assert m.hi < F("2.549373")
    for reciprocal, sign, roots in [
            (False, 1, [z1]), (True, 1, [w4]),
            (False, -1, [z5,z6]), (True, -1, [w2,w3])]:
        print("chart", "reciprocal" if reciprocal else "primary", "contact sign", sign)
        check_quotient(residual(phases, m, roots, reciprocal, sign))
    candidate = [q[1]/(1+q[0]), -q[2]/(1+q[3]), q[5]/(1+q[4]),
                 -q[7]/(1-q[6]), q[9]/(1+q[8])]
    local = [Interval(c-PHASE_RADIUS, c+PHASE_RADIUS) for c in PHASE_CENTER]
    assert all(x.lo < p.lo <= p.hi < x.hi for p,x in zip(candidate,local))
    rows = []
    for z,sign,reciprocal in zip(q[10:16], (1,-1,-1,1,-1,-1), (0,1,1,1,0,0)):
        den = 1+z*z
        u,v = ((z*z-1 if reciprocal else 1-z*z)/den, 2*z/den)
        cos,sin = u,v
        row = []
        for k,(x,p) in enumerate(zip(local,candidate),2):
            cos,sin = u*cos-v*sin, v*cos+u*sin
            a,b = (cos,-sin) if k == 3 else (sin,cos)
            flip = -1 if k == 5 else 1
            row.append(rounded(sign*flip*(b*(1-x*p)-a*(x+p))))
        rows.append(row)
    cofactors = [(-1)**i*determinant(rows[:i]+rows[i+1:]) for i in range(6)]
    print("alternating secant cofactors", [x.display() for x in cofactors])
    assert all(x.lo > 0 for x in cofactors) or all(x.hi < 0 for x in cofactors)
    print("Exact rational epigraph and cofactor assertions passed.")


if __name__ == "__main__":
    main()
