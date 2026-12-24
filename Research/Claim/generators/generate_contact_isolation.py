# Adapted from the Apache-2.0 four-harmonic contact certificate generator by Keaton Coletti and Pawel Kalczynski.
"""Exact rational bounds for the centered contraction of the frozen contact system."""

import argparse

import sympy as sp

CENTER = tuple(map(sp.Rational, """
0.937153393008 -0.348917637808 0.674457868025 0.738313337451 0.586793437049 0.809736662278 -0.506686615161 -0.862130311506 0.880155652944 0.474685186824 0.156792827935 0.212023481407 -0.373988378998 -0.777050822597 -0.606072414476 -0.262084315856 2.549371879489
""".split()))
BOX = tuple((sp.Rational(lo), sp.Rational(hi)) for lo, hi in [['0.93714', '0.93717'], ['-0.34893', '-0.34890'], ['0.67444', '0.67448'], ['0.73830', '0.73833'], ['0.58677', '0.58681'], ['0.80972', '0.80975'], ['-0.50671', '-0.50667'], ['-0.86215', '-0.86211'], ['0.88014', '0.88018'], ['0.47467', '0.47470'], ['0.15677', '0.15682'], ['0.21200', '0.21205'], ['-0.37402', '-0.37396'], ['-0.77708', '-0.77702'], ['-0.60610', '-0.60604'], ['-0.26211', '-0.26205'], ['2.54935', '2.54940']])
SCALE = tuple(sp.ceiling(10**5 * max(c-lo, hi-c)) / 10**5
              for c, (lo, hi) in zip(CENTER, BOX))
RADIUS = sp.Rational(1, 10**6)
Y = sp.symbols("y0:17")


def polynomials():
    q = [c + r*y for c, r, y in zip(CENTER, SCALE, Y)]
    phases = [(1, 0)] + list(zip(q[:10:2], q[1:10:2]))
    equations = [c*c + s*s - 1 for c, s in phases[1:]]
    for i, (z, sign) in enumerate(zip(q[10:16], (1, -1, -1, 1, -1, -1))):
        den, u, v = 1+z*z, 1-z*z, 2*z
        if i in (1, 2, 3):
            u = -u
        value, slope, cos, sin = -sign*q[16]*den**6, 0, 1, 0
        for k, (c, s) in enumerate(phases, 1):
            cos, sin = sp.expand(u*cos-v*sin), sp.expand(v*cos+u*sin)
            value += (c*sin+s*cos)*den**(6-k)
            slope += k*(c*cos-s*sin)*den**(6-k)
        equations.extend((value, slope))
    return [sp.Poly(expr, *Y) for expr in equations]


def lean_rat(value):
    n, d = map(int, sp.Rational(value).as_numer_denom())
    return str(n) if d == 1 else f"({n} / {d})"


def lean_vector(values):
    return "![" + ", ".join(values) + "]"


def lean_matrix(matrix):
    return "![\n  " + ",\n  ".join(
        lean_vector(lean_rat(value) for value in matrix.row(i))
        for i in range(matrix.rows)
    ) + "]"


def emit(linear, inverse, polys, emit_row=None):
    """Emit the exact centered coefficients and the Lean expansion proofs."""
    print("private noncomputable def center : Vec :=\n  " + lean_vector(map(lean_rat, CENTER)))
    print("private noncomputable def scale : Vec :=\n  " + lean_vector(map(lean_rat, SCALE)))
    print("private noncomputable def point (x : Vec) : Vec := fun i => center i + scale i * x i")
    print("private def linear : Mat := " + lean_matrix(linear))
    print("private def inverse : Mat := " + lean_matrix(inverse))
    rows = []
    indices = range(len(Y)) if emit_row is None else (emit_row,)
    for i, poly in enumerate(polys):
        terms = []
        if i in indices:
            for powers, coef in poly.terms():
                if sum(powers) == 1:
                    continue
                factors = [str(j) for j, count in enumerate(powers) for _ in range(count)]
                terms.append(f"({lean_rat(coef)}, [{', '.join(factors)}])")
        row = f"remainderRow{i}"
        rows.append(row)
        print(f"private def {row} : Poly :=\n  [" + ",\n    ".join(terms) + "]")
    print("private def remainder : Fin 17 → Poly :=\n  " + lean_vector(rows))
    for i in indices:
        print(f"""
private theorem expansion_{i} (x : Vec) :
    equations (point x) {i} = matApply linear x {i} + eval x (remainder {i}) := by
  norm_num [equations, point, center, scale, matApply, linear, remainder, remainderRow{i}, eval,
    monomial, Fin.sum_univ_succ, Matrix.cons_val, contactValue, contactValueReciprocal,
    contactSlope, contactSlopeReciprocal, Q, Qr, R, Rr, D, U, V, waveNumerator,
    modeTerm, derivativeNumerator, derivativeMode, harmonic]
  ring""")
    if emit_row is None:
        print("""
private theorem expansion (x : Vec) :
    equations (point x) = matApply linear x + (fun i => eval x (remainder i)) := by
  funext i
  fin_cases i""")
        for i in indices:
            print(f"  · exact expansion_{i} x")


def main():
    parser = argparse.ArgumentParser()
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--emit", action="store_true")
    mode.add_argument("--emit-row", type=int, choices=range(len(Y)),
                      help="Emit only the specified contact-system row")
    args = parser.parse_args()
    polys = polynomials()
    linear = sp.Matrix([[p.coeff_monomial(y) for y in Y] for p in polys])
    inverse = linear.inv()
    assert inverse * linear == sp.eye(len(Y))
    if args.emit or args.emit_row is not None:
        emit(linear, inverse, polys, args.emit_row)
        return
    weights = sp.Matrix([
        sum(abs(c)*sum(m) for m, c in p.terms() if sum(m) >= 2)
        for p in polys
    ])
    lipschitz = max(inverse.applyfunc(abs)*weights)
    residual = max(map(abs, inverse*sp.Matrix([p.coeff_monomial(1) for p in polys])))
    for c, r, (lo, hi) in zip(CENTER, SCALE, BOX):
        assert c-r <= lo < c-r*RADIUS < c+r*RADIUS < hi <= c+r
    print("Center", CENTER)
    print("Scale", SCALE)
    print("Terms per row", [len(p.terms()) for p in polys])
    print("Lipschitz bound", float(lipschitz))
    print("Center displacement bound", float(residual))
    assert lipschitz < sp.Rational(3, 4)
    assert residual < RADIUS/4
    print("Exact rational contraction assertions passed.")


if __name__ == "__main__":
    main()
