import MathResearch.CFM6.Proof
import MathResearch.CFM6.CoverData

set_option autoImplicit false

namespace CFM.Six

open Contact

private theorem cover_all (flip4 flip5 flip6 : Bool) :
    PhaseCover.Exterior flip4 flip5 flip6 PhaseCover.unit := by
  cases flip4 <;> cases flip5 <;> cases flip6
  · exact PhaseCover.cover7_unit
  · exact PhaseCover.cover6_unit
  · exact PhaseCover.cover5_unit
  · exact PhaseCover.cover4_unit
  · exact PhaseCover.cover3_unit
  · exact PhaseCover.cover2_unit
  · exact PhaseCover.cover1_unit
  · exact PhaseCover.cover0_unit

/-- Exact Case A minimum and all optimizing phases for six equal harmonics. -/
theorem caseA :
    ∃ q : Vec,
      InBox q ∧ TightBox q ∧ equations q = 0 ∧
      (∀ r : Vec, InBox r ∧ equations r = 0 → r = q) ∧
      Feasible (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) (q 7) (q 8) (q 9) (q 16) ∧
      optimalPeak = q 16 / Real.sqrt 12 ∧
      optimalCrestFactor = 2 * (q 16 / Real.sqrt 12) ∧
      (∃ a b c d e f : ℝ, peak a b c d e f = q 16 / Real.sqrt 12) ∧
      ∀ a b c d e f : ℝ,
        (∃ t ∈ Set.Icc (0 : ℝ) 1, |unitWave a b c d e f t| = peak a b c d e f) ∧
        q 16 / Real.sqrt 12 ≤ peak a b c d e f ∧
        (peak a b c d e f = q 16 / Real.sqrt 12 ↔
          Orbit q (Real.cos (b - 2 * a)) (Real.sin (b - 2 * a))
            (Real.cos (c - 3 * a)) (Real.sin (c - 3 * a))
            (Real.cos (d - 4 * a)) (Real.sin (d - 4 * a))
            (Real.cos (e - 5 * a)) (Real.sin (e - 5 * a))
        (Real.cos (f - 6 * a)) (Real.sin (f - 6 * a))) ∧
        rms a b c d e f = 1 / 2 ∧ crestFactor a b c d e f = 2 * peak a b c d e f :=
  caseA_from_cover cover_all

end CFM.Six
