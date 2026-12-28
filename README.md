# Exact Crest-Factor Minimization for Six Equal-Amplitude Harmonics in Lean

| Quantity | Exact value | Decimal approximation |
| --- | --- | ---: |
| Minimum absolute peak | $m_\star/\sqrt{12}$ | 0.735940270 |
| Minimum conventional crest factor | $2m_\star/\sqrt{12}$ | 1.471880541 |
| Unscaled contact height | $m_\star$ | 2.5493718795 |
| Mean square for every phase vector | $1/4$ | 0.25 |
| RMS for every phase vector | $1/2$ | 0.5 |

For the first six consecutive sine harmonics with equal amplitudes $1/\sqrt{12}$, the minimum absolute peak on the closed unit period is $m_\star/\sqrt{12}$. Every phase vector has RMS $1/2$, so the minimum conventional crest factor is $2m_\star/\sqrt{12}$. The unscaled height $m_\star$ is the last coordinate of the unique real tuple specified below. Time is in periods, phases are in radians, and the peak, RMS, and crest factor are dimensionless under this normalization.

For any six real phases $\phi_1,\ldots,\phi_6$ in radians, put
$$
f_\phi(t)=\frac{1}{\sqrt{12}}\sum_{j=1}^6\sin(2\pi jt+\phi_j),
\qquad P_6(\phi)=\max_{0\le t\le 1}|f_\phi(t)|.
$$
Time is measured in periods. Case A denotes this choice of six consecutive harmonics, beginning with the fundamental, with equal amplitudes and no DC term. The claim is that the minimum over all phases is attained at $m_\star/\sqrt{12}$, with the equality classification below.

With $x=2\pi t+\phi_1$ and $\theta_j=\phi_j-j\phi_1$, let $(c_j,s_j)=(\cos\theta_j,\sin\theta_j)$ and set $(c_1,s_1)=(1,0)$. For a primary time coordinate $z$ set $(D,U,V)=(1+z^2,1-z^2,2z)$. For a reciprocal time coordinate $w$ set $(D,U,V)=(1+w^2,w^2-1,2w)$. In either chart start with $(C_0,S_0)=(1,0)$ and put
$$
(C_j,S_j)=(U C_{j-1}-V S_{j-1},\,V C_{j-1}+U S_{j-1}).
$$
The two numerators are
$$
Q=\sum_{j=1}^6(c_j S_j+s_j C_j)D^{6-j},
\qquad R=\sum_{j=1}^6j(c_j C_j-s_j S_j)D^{6-j}.
$$
The 17 equations consist of $c_j^2+s_j^2=1$ for $j=2,\ldots,6$ and the pairs $Q-\sigma_i mD^6=0$, $R=0$ at $(z_1,w_2,w_3,w_4,z_5,z_6)$ with signs $(+,-,-,+,-,-)$. Use the corresponding chart for each contact. All box endpoints in the following table are exact rationals.

| Coordinate | Lower endpoint | Upper endpoint |
| --- | ---: | ---: |
| $c_2$ | 0.93714 | 0.93717 |
| $s_2$ | -0.34893 | -0.34890 |
| $c_3$ | 0.67444 | 0.67448 |
| $s_3$ | 0.73830 | 0.73833 |
| $c_4$ | 0.58677 | 0.58681 |
| $s_4$ | 0.80972 | 0.80975 |
| $c_5$ | -0.50671 | -0.50667 |
| $s_5$ | -0.86215 | -0.86211 |
| $c_6$ | 0.88014 | 0.88018 |
| $s_6$ | 0.47467 | 0.47470 |
| $z_1$ | 0.15677 | 0.15682 |
| $w_2$ | 0.21200 | 0.21205 |
| $w_3$ | -0.37402 | -0.37396 |
| $w_4$ | -0.77708 | -0.77702 |
| $z_5$ | -0.60610 | -0.60604 |
| $z_6$ | -0.26211 | -0.26205 |
| $m$ | 2.54935 | 2.54940 |

Equality holds precisely for the following five relative cosine and sine pairs, with $\varepsilon,\eta\in\{-1,1\}$ and the starred pairs from the unique root.
$$
(\varepsilon c_{2\star},\varepsilon\eta s_{2\star}),\quad
(c_{3\star},\eta s_{3\star}),\quad
(\varepsilon c_{4\star},\varepsilon\eta s_{4\star}),\quad
(c_{5\star},\eta s_{5\star}),\quad
(\varepsilon c_{6\star},\varepsilon\eta s_{6\star}).
$$

Proof first verified in Lean at `2026-12-24T08:21:40+00:00` (UTC). The original proof snapshot is tagged `proof-v1` at commit `a382e7170585f480e7d329bc18110cb73b0b74bb`.

## Lean result

```lean
CFM.Six.caseA : ∃ q,
  CFM.Six.Contact.InBox q ∧
    CFM.Six.Contact.TightBox q ∧
      CFM.Six.Contact.equations q = 0 ∧
        (∀ (r : CFM.Six.Contact.Vec), CFM.Six.Contact.InBox r ∧ CFM.Six.Contact.equations r = 0 → r = q) ∧
          CFM.Six.Feasible (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) (q 7) (q 8) (q 9) (q 16) ∧
            CFM.Six.optimalPeak = q 16 / √12 ∧
              CFM.Six.optimalCrestFactor = 2 * (q 16 / √12) ∧
                (∃ a b c d e f, CFM.Six.peak a b c d e f = q 16 / √12) ∧
                  ∀ (a b c d e f : ℝ),
                    (∃ t ∈ Set.Icc 0 1, |CFM.Six.unitWave a b c d e f t| = CFM.Six.peak a b c d e f) ∧
                      q 16 / √12 ≤ CFM.Six.peak a b c d e f ∧
                        (CFM.Six.peak a b c d e f = q 16 / √12 ↔
                            CFM.Six.Orbit q (Real.cos (b - 2 * a)) (Real.sin (b - 2 * a)) (Real.cos (c - 3 * a))
                              (Real.sin (c - 3 * a)) (Real.cos (d - 4 * a)) (Real.sin (d - 4 * a))
                              (Real.cos (e - 5 * a)) (Real.sin (e - 5 * a)) (Real.cos (f - 6 * a))
                              (Real.sin (f - 6 * a))) ∧
                          CFM.Six.rms a b c d e f = 1 / 2 ∧
                            CFM.Six.crestFactor a b c d e f = 2 * CFM.Six.peak a b c d e f
```

Transitive axioms: Classical.choice, Quot.sound, propext.

The exact source and dependency pins are listed in `SHA256SUMS` and `lake-manifest.json`.

## Reproduce

On Linux, install Git, Bash, Python 3.11 or later, and [Elan](https://lean-lang.org/install/manual/).
Clone this repository, check out the commit you want to verify, and run `bash verify.sh` from the repository root.
The verifier fetches the pinned dependencies and the official Mathlib cache,
recreates any generated certificates, builds the required libraries, and compares
the elaborated statements and transitive axioms with the recorded results.
Lake builds the `MathResearch` library as part of verification.
The main declaration is in `Research/Claim/Main.lean`.
The dependency report, axiom audit, and `verification-receipt.json` are written under `verification-run/`.

Allow at least 15 GiB for Lean, Mathlib and a fresh package checkout. The first run
requires an internet connection for the pinned downloads.

See the [optional bounded build and certificate regeneration instructions](Research/Claim/REPLICATION.md).

## Citation and license

Use `CITATION.cff` for attribution. See `LICENSE` for reuse terms.

The source credits lemmas adapted from the [two-harmonic Lean proof](https://github.com/csuf-dr-k/two-harmonic-crest-factor-lean/blob/c08c67e5033821650e32a1687db20511fa218a65/Research/Claim/Main.lean) by Keaton Coletti and Pawel Kalczynski (Apache-2.0).

## References

- Periodic signals with minimal power fluctuations. https://doi.org/10.1121/1.401678
- Crest factor optimization of the multisine waveform for bioimpedance spectroscopy. https://doi.org/10.1088/0967-3334/35/6/1019
- Crest-factor minimization using nonlinear Chebyshev approximation methods. https://doi.org/10.1109/19.119778
- Improved crest factor minimization of multisine excitation signals using nonlinear optimization. https://doi.org/10.1016/j.automatica.2022.110654
