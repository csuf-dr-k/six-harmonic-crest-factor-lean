module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover4RRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-65 / 192) true)
        (Tree.witness (-13 / 32) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-27 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-37 / 96) true)
                (Tree.witness (96 / 59) false))
              (Tree.witness (-7 / 16) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-79 / 192) true)
                (Tree.witness (96 / 55) false))
              (Tree.witness (-11 / 24) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-77 / 192) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-3 / 8) true)
                          (Tree.split
                            (Tree.witness (25000000 / 5300587) true)
                            (Tree.witness (-73 / 192) true)))
                        (Tree.witness (-13 / 32) true)))
                    (Tree.witness (-1 / 24) false))
                  (Tree.split
                    (Tree.witness (-79 / 192) true)
                    (Tree.witness (-5 / 96) false)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 115) false)
                    (Tree.witness (192 / 113) false))
                  (Tree.witness (8 / 5) false)))
              (Tree.split
                (Tree.witness (-27 / 64) true)
                (Tree.split
                  (Tree.witness (-1 / 64) false)
                  (Tree.witness (-85 / 192) true))))))
        (Tree.split
          (Tree.witness (-11 / 24) true)
          (Tree.split
            (Tree.witness (-15 / 32) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-7 / 16) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-85 / 192) true)
                    (Tree.split
                      (Tree.witness (-89 / 192) true)
                      (Tree.split
                        (Tree.witness (192 / 121) false)
                        (Tree.witness (-15 / 32) true))))
                  (Tree.witness (-47 / 96) true)))
              (Tree.witness (-91 / 192) true))))))
    (Tree.witness (-27 / 64) true))

private theorem cover4RRRLLLL : Exterior false true true (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false true true (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 cover4RRRLLLLTree (by decide +kernel)

private def cover4RRRLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-23 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-11 / 32) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-17 / 48) true)
                (Tree.split
                  (Tree.witness (-65 / 192) true)
                  (Tree.witness (-192 / 173) true)))
              (Tree.witness (-71 / 192) true)))
          (Tree.witness (-73 / 192) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-32 / 31) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-17 / 48) true)
                  (Tree.witness (-96 / 89) true))
                (Tree.witness (-1 / 32) false))
              (Tree.witness (-192 / 175) true)))
          (Tree.witness (-35 / 96) true))
        (Tree.split
          (Tree.witness (-50000000 / 38852541) true)
          (Tree.witness (-1 / 32) false))))
    (Tree.split
      (Tree.witness (-37 / 96) true)
      (Tree.split
        (Tree.witness (-71 / 192) true)
        (Tree.witness (-50000000 / 38852541) true))))

private theorem cover4RRRLLLRLL : Exterior false true true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) :=
  check_sound false true true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 cover4RRRLLLRLLTree (by decide +kernel)

private def cover4RRRLLLRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.split
            (Tree.witness (-19 / 48) true)
            (Tree.split
              (Tree.witness (-77 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-25 / 64) true)
                  (Tree.witness (192 / 43) true))
                (Tree.witness (-5 / 12) true)))))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.witness (-79 / 192) true)
        (Tree.witness (96 / 23) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.split
            (Tree.witness (64 / 15) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.witness (32 / 7) true))
                (Tree.witness (-19 / 48) true))
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.witness (-73 / 192) true)))))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.witness (-35 / 96) true)
        (Tree.witness (48 / 11) true))))

private theorem cover4RRRLLLRLRLL : Exterior false true true (⟨(0), (1 / 4), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true true (⟨(0), (1 / 4), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 1 cover4RRRLLLRLRLLTree (by decide +kernel)

private def cover4RRRLLLRLRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1 / 192) false)
                (Tree.witness (-17 / 48) true))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (-5 / 192) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 91) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-5 / 192) false)
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.split
          (Tree.witness (-1 / 64) false)
          (Tree.split
            (Tree.witness (-24 / 23) true)
            (Tree.witness (-7 / 192) false))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-64 / 57) true))
                (Tree.witness (-13 / 32) true)))
            (Tree.witness (-27 / 64) true))
          (Tree.split
            (Tree.witness (-32 / 29) true)
            (Tree.witness (-19 / 48) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) true)
            (Tree.witness (-25 / 64) true))
          (Tree.witness (-48 / 43) true))))
    (Tree.split
      (Tree.witness (192 / 43) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 119) false)
            (Tree.split
              (Tree.witness (-77 / 192) true)
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (64 / 15) true))
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 59) false)
            (Tree.split
              (Tree.witness (-3 / 64) false)
              (Tree.witness (48 / 29) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 59) true)
              (Tree.witness (48 / 11) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.witness (-7 / 192) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-77 / 192) true)
                    (Tree.witness (-64 / 55) true))
                  (Tree.witness (-50000000 / 38852541) true)))
              (Tree.witness (64 / 15) true)))))))

private theorem cover4RRRLLLRLRLRLL : Exterior false true true (⟨(1 / 4), (1 / 2), (1 / 2), (3 / 4), (0), (1 / 4), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true true (⟨(1 / 4), (1 / 2), (1 / 2), (3 / 4), (0), (1 / 4), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 3 cover4RRRLLLRLRLRLLTree (by decide +kernel)

private def cover4RRRLLLRLRLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-1 / 24) false)
    (Tree.split
      (Tree.split
        (Tree.witness (48 / 11) true)
        (Tree.split
          (Tree.witness (-7 / 192) false)
          (Tree.split
            (Tree.witness (96 / 23) true)
            (Tree.witness (-5 / 96) false))))
      (Tree.split
        (Tree.split
          (Tree.witness (-41 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-27 / 64) true)
              (Tree.witness (32 / 7) true))
            (Tree.witness (-85 / 192) true)))
        (Tree.split
          (Tree.witness (-11 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1 / 16) false)
              (Tree.witness (4) true))
            (Tree.witness (-7 / 96) false))))))

private theorem cover4RRRLLLRLRLRLR : Exterior false true true (⟨(1 / 4), (1 / 2), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true true (⟨(1 / 4), (1 / 2), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 3 cover4RRRLLLRLRLRLRTree (by decide +kernel)


private theorem cover4RRRLLLRLRLRL : Exterior false true true (⟨(1 / 4), (1 / 2), (1 / 2), (3 / 4), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (1 / 2), (3 / 4), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 2 = (⟨(1 / 4), (1 / 2), (1 / 2), (3 / 4), (0), (1 / 4), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (1 / 2), (3 / 4), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 2 = (⟨(1 / 4), (1 / 2), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(1 / 4), (1 / 2), (1 / 2), (3 / 4), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 2 (hl.symm ▸ cover4RRRLLLRLRLRLL) (hr.symm ▸ cover4RRRLLLRLRLRLR)

private def cover4RRRLLLRLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 43) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-1 / 48) false))
                (Tree.witness (-67 / 192) true))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.split
            (Tree.witness (-192 / 179) true)
            (Tree.split
              (Tree.witness (-192 / 175) true)
              (Tree.witness (32 / 7) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) true)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) true)
              (Tree.split
                (Tree.witness (-6) false)
                (Tree.witness (-50000000 / 38852541) true))))
          (Tree.witness (-12 / 11) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) true)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-37 / 96) true)
                  (Tree.witness (-50000000 / 38852541) true))
                (Tree.witness (-50000000 / 38852541) true))))
          (Tree.witness (-50000000 / 38852541) true))
        (Tree.witness (-50000000 / 38852541) true)))
    (Tree.split
      (Tree.witness (32 / 7) true)
      (Tree.split
        (Tree.witness (64 / 15) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 173) true)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 47) true)
                (Tree.witness (-50000000 / 38852541) true))
              (Tree.witness (48 / 11) true)))
          (Tree.split
            (Tree.witness (-192 / 179) true)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) true)
              (Tree.witness (64 / 15) true)))))))

private theorem cover4RRRLLLRLRLRRL : Exterior false true true (⟨(1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 4), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true true (⟨(1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 4), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 3 cover4RRRLLLRLRLRRLTree (by decide +kernel)

private def cover4RRRLLLRLRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1 / 64) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-67 / 192) true)
              (Tree.witness (64 / 15) true))
            (Tree.witness (-7 / 192) false)))
        (Tree.witness (-1 / 32) false))
      (Tree.split
        (Tree.witness (-19 / 48) true)
        (Tree.witness (-5 / 96) false)))
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 43) true)
        (Tree.witness (-8) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 47) true)
            (Tree.split
              (Tree.witness (-7 / 16) true)
              (Tree.witness (48 / 11) true)))
          (Tree.witness (96 / 25) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1 / 24) false)
              (Tree.witness (96 / 23) true))
            (Tree.witness (-5 / 96) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 9) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-50000000 / 38852541) true)
                      (Tree.witness (-27 / 64) true))
                    (Tree.witness (-50000000 / 38852541) true))
                  (Tree.witness (-50000000 / 38852541) true)))
              (Tree.witness (-192 / 25) false))
            (Tree.split
              (Tree.witness (-1 / 16) false)
              (Tree.witness (-192 / 19) false)))))))

private theorem cover4RRRLLLRLRLRRR : Exterior false true true (⟨(1 / 4), (1 / 2), (3 / 4), (1), (1 / 4), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true true (⟨(1 / 4), (1 / 2), (3 / 4), (1), (1 / 4), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 3 cover4RRRLLLRLRLRRRTree (by decide +kernel)


private theorem cover4RRRLLLRLRLRR : Exterior false true true (⟨(1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 2 = (⟨(1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 4), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 2 = (⟨(1 / 4), (1 / 2), (3 / 4), (1), (1 / 4), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 2 (hl.symm ▸ cover4RRRLLLRLRLRRL) (hr.symm ▸ cover4RRRLLLRLRLRRR)


private theorem cover4RRRLLLRLRLR : Exterior false true true (⟨(1 / 4), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(1 / 4), (1 / 2), (1 / 2), (3 / 4), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(1 / 4), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 1 (hl.symm ▸ cover4RRRLLLRLRLRL) (hr.symm ▸ cover4RRRLLLRLRLRR)


private theorem cover4RRRLLLRLRL : Exterior false true true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(0), (1 / 4), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 (hl.symm ▸ cover4RRRLLLRLRLL) (hr.symm ▸ cover4RRRLLLRLRLR)

private def cover4RRRLLLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-41 / 96) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-85 / 192) true)
              (Tree.witness (48 / 11) true))
            (Tree.split
              (Tree.witness (-27 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-5 / 12) true)
                  (Tree.witness (48 / 11) true))
                (Tree.witness (-85 / 192) true))))
          (Tree.witness (-91 / 192) true)))
      (Tree.witness (-89 / 192) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-37 / 96) true)
        (Tree.split
          (Tree.split
            (Tree.witness (48 / 11) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.witness (-50000000 / 38852541) true))
                  (Tree.witness (192 / 43) true))
                (Tree.witness (-77 / 192) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.witness (48 / 11) true))
                (Tree.split
                  (Tree.witness (-27 / 64) true)
                  (Tree.witness (48 / 11) true)))))
          (Tree.split
            (Tree.witness (-27 / 64) true)
            (Tree.split
              (Tree.witness (-85 / 192) true)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.witness (-15 / 32) true))))))
      (Tree.witness (-85 / 192) true)))

private theorem cover4RRRLLLRLRRL : Exterior false true true (⟨(0), (1 / 4), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true true (⟨(0), (1 / 4), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 cover4RRRLLLRLRRLTree (by decide +kernel)

private def cover4RRRLLLRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-13 / 32) true)
          (Tree.witness (-50000000 / 38852541) true))
        (Tree.witness (-50000000 / 38852541) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-41 / 96) true)
                (Tree.witness (192 / 119) false))
              (Tree.witness (-11 / 24) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.witness (64 / 41) false))
              (Tree.split
                (Tree.witness (-85 / 192) true)
                (Tree.witness (96 / 65) false))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.witness (96 / 59) false))
              (Tree.split
                (Tree.witness (-43 / 96) true)
                (Tree.witness (64 / 41) false)))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) true)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.split
                  (Tree.witness (192 / 125) false)
                  (Tree.split
                    (Tree.witness (-43 / 96) true)
                    (Tree.witness (-50000000 / 38852541) true)))))))
        (Tree.split
          (Tree.witness (-29 / 64) true)
          (Tree.split
            (Tree.witness (-89 / 192) true)
            (Tree.witness (-50000000 / 38852541) true)))))
    (Tree.witness (-85 / 192) true))

private theorem cover4RRRLLLRLRRRL : Exterior false true true (⟨(1 / 4), (1 / 2), (1 / 2), (3 / 4), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true true (⟨(1 / 4), (1 / 2), (1 / 2), (3 / 4), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 cover4RRRLLLRLRRRLTree (by decide +kernel)

private def cover4RRRLLLRLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.split
                  (Tree.witness (192 / 43) true)
                  (Tree.witness (-50000000 / 38852541) true)))
              (Tree.split
                (Tree.witness (-5 / 12) true)
                (Tree.split
                  (Tree.witness (48 / 11) true)
                  (Tree.witness (-41 / 96) true))))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) true)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.split
                  (Tree.witness (48 / 11) true)
                  (Tree.witness (-50000000 / 38852541) true)))))
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) true)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 47) true)
                    (Tree.witness (-50000000 / 38852541) true))
                  (Tree.witness (-50000000 / 38852541) true))))
            (Tree.witness (-50000000 / 38852541) true)))
        (Tree.witness (-50000000 / 38852541) true)))
    (Tree.split
      (Tree.witness (-27 / 64) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-85 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-85 / 192) true)
                (Tree.witness (192 / 53) true))
              (Tree.witness (-89 / 192) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-27 / 64) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-50000000 / 38852541) true)
                          (Tree.witness (4) true))
                        (Tree.witness (-29 / 64) true))
                      (Tree.split
                        (Tree.witness (-50000000 / 38852541) true)
                        (Tree.witness (-83 / 192) true))))
                  (Tree.witness (-11 / 24) true)))
              (Tree.witness (-11 / 24) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 49) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-50000000 / 38852541) true)
                        (Tree.split
                          (Tree.witness (-50000000 / 38852541) true)
                          (Tree.witness (4) true)))
                      (Tree.witness (-50000000 / 38852541) true)))
                  (Tree.witness (-50000000 / 38852541) true)))
              (Tree.witness (-41 / 96) true))))
        (Tree.witness (-91 / 192) true))))

private theorem cover4RRRLLLRLRRRR : Exterior false true true (⟨(1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true true (⟨(1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 cover4RRRLLLRLRRRRTree (by decide +kernel)


private theorem cover4RRRLLLRLRRR : Exterior false true true (⟨(1 / 4), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 = (⟨(1 / 4), (1 / 2), (1 / 2), (3 / 4), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 = (⟨(1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(1 / 4), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 (hl.symm ▸ cover4RRRLLLRLRRRL) (hr.symm ▸ cover4RRRLLLRLRRRR)


private theorem cover4RRRLLLRLRR : Exterior false true true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 = (⟨(0), (1 / 4), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 (hl.symm ▸ cover4RRRLLLRLRRL) (hr.symm ▸ cover4RRRLLLRLRRR)


private theorem cover4RRRLLLRLR : Exterior false true true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover4RRRLLLRLRL) (hr.symm ▸ cover4RRRLLLRLRR)


private theorem cover4RRRLLLRL : Exterior false true true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover4RRRLLLRLL) (hr.symm ▸ cover4RRRLLLRLR)

private def cover4RRRLLLRRTree : Tree :=
  (Tree.split
    (Tree.witness (-71 / 192) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-85 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-27 / 64) true)
              (Tree.witness (48 / 13) true))
            (Tree.witness (-5 / 12) true)))
        (Tree.split
          (Tree.witness (-3 / 64) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-11 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (96 / 23) true)
                      (Tree.witness (-5 / 96) false))
                    (Tree.split
                      (Tree.witness (96 / 23) true)
                      (Tree.split
                        (Tree.witness (-1 / 16) false)
                        (Tree.witness (-8) false))))
                  (Tree.split
                    (Tree.witness (-11 / 192) false)
                    (Tree.witness (-96 / 11) false)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-29 / 64) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-85 / 192) true)
                        (Tree.witness (192 / 47) true))
                      (Tree.witness (-11 / 24) true)))
                  (Tree.witness (-13 / 192) false))))
            (Tree.witness (-5 / 96) false))))
      (Tree.witness (-11 / 24) true)))

private theorem cover4RRRLLLRR : Exterior false true true (⟨(0), (1 / 2), (1 / 2), (1), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false true true (⟨(0), (1 / 2), (1 / 2), (1), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) 3 cover4RRRLLLRRTree (by decide +kernel)


private theorem cover4RRRLLLR : Exterior false true true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(0), (1 / 2), (1 / 2), (1), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover4RRRLLLRL) (hr.symm ▸ cover4RRRLLLRR)


private theorem cover4RRRLLL : Exterior false true true (⟨(0), (1 / 2), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(0), (1 / 2), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover4RRRLLLL) (hr.symm ▸ cover4RRRLLLR)

private def cover4RRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-5 / 96) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-5 / 12) true)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) true)
              (Tree.witness (-5 / 12) true)))
          (Tree.witness (-13 / 192) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-7 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-11 / 192) false)
                (Tree.witness (48 / 29) false))
              (Tree.witness (-13 / 192) false)))
          (Tree.witness (-1 / 24) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-7 / 16) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1 / 12) false)
                  (Tree.witness (-50000000 / 38852541) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 121) false)
                      (Tree.split
                        (Tree.witness (8 / 5) false)
                        (Tree.witness (-41 / 96) true)))
                    (Tree.witness (-7 / 96) false))
                  (Tree.split
                    (Tree.witness (-23 / 48) true)
                    (Tree.split
                      (Tree.witness (-31 / 64) true)
                      (Tree.witness (-50000000 / 38852541) true)))))
              (Tree.witness (-29 / 64) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-79 / 192) true)
                (Tree.split
                  (Tree.witness (-1 / 12) false)
                  (Tree.witness (-91 / 192) true)))
              (Tree.witness (-89 / 192) true))
            (Tree.witness (-3 / 32) false)))))
    (Tree.witness (-17 / 192) false))

private theorem cover4RRRLLRL : Exterior false true true (⟨(1 / 2), (1), (0), (1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false true true (⟨(1 / 2), (1), (0), (1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 cover4RRRLLRLTree (by decide +kernel)

private def cover4RRRLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-1 / 24) false)
        (Tree.witness (-50000000 / 38852541) true))
      (Tree.witness (-50000000 / 38852541) true))
    (Tree.witness (-50000000 / 38852541) true))

private theorem cover4RRRLLRRLL : Exterior false true true (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) :=
  check_sound false true true (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 cover4RRRLLRRLLTree (by decide +kernel)

private def cover4RRRLLRRLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-1 / 64) false)
        (Tree.witness (-50000000 / 38852541) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 55) false)
              (Tree.split
                (Tree.witness (-5 / 96) false)
                (Tree.witness (192 / 43) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-32 / 31) true)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (-7 / 192) false)
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 107) false)
              (Tree.witness (-3 / 64) false))
            (Tree.split
              (Tree.witness (-64 / 63) true)
              (Tree.split
                (Tree.witness (-5 / 96) false)
                (Tree.witness (-48 / 7) false)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 29) false)
              (Tree.witness (-1 / 24) false))
            (Tree.split
              (Tree.witness (-192 / 179) true)
              (Tree.split
                (Tree.witness (-11 / 192) false)
                (Tree.witness (8 / 5) false))))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 179) true)
              (Tree.witness (-13 / 192) false))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) true)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.witness (64 / 39) false)))))))
    (Tree.witness (-1 / 24) false))

private theorem cover4RRRLLRRLRLLL : Exterior false true true (⟨(1 / 2), (3 / 4), (1 / 2), (3 / 4), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true true (⟨(1 / 2), (3 / 4), (1 / 2), (3 / 4), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 2 cover4RRRLLRRLRLLLTree (by decide +kernel)

private def cover4RRRLLRRLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-6) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.witness (-32 / 5) false))
            (Tree.witness (-192 / 175) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) true)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.split
                  (Tree.witness (-32 / 5) false)
                  (Tree.witness (-50000000 / 38852541) true))))
            (Tree.witness (-192 / 173) true))
          (Tree.witness (-50000000 / 38852541) true))))
    (Tree.split
      (Tree.witness (-5 / 96) false)
      (Tree.split
        (Tree.witness (-192 / 25) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-7 / 96) false)
                (Tree.split
                  (Tree.witness (-48 / 7) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-13 / 192) false)
                      (Tree.witness (-8) false))
                    (Tree.witness (-7 / 96) false))))
              (Tree.witness (-5 / 64) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.witness (-64 / 9) false))
              (Tree.witness (-1 / 16) false)))
          (Tree.split
            (Tree.witness (-13 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.witness (-96 / 13) false))
              (Tree.witness (-1 / 12) false)))))))

private theorem cover4RRRLLRRLRLLR : Exterior false true true (⟨(1 / 2), (3 / 4), (3 / 4), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true true (⟨(1 / 2), (3 / 4), (3 / 4), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 2 cover4RRRLLRRLRLLRTree (by decide +kernel)


private theorem cover4RRRLLRRLRLL : Exterior false true true (⟨(1 / 2), (3 / 4), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (3 / 4), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(1 / 2), (3 / 4), (1 / 2), (3 / 4), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (3 / 4), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(1 / 2), (3 / 4), (3 / 4), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(1 / 2), (3 / 4), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 1 (hl.symm ▸ cover4RRRLLRRLRLLL) (hr.symm ▸ cover4RRRLLRRLRLLR)

private def cover4RRRLLRRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 109) false)
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.split
                  (Tree.witness (-13 / 192) false)
                  (Tree.witness (-192 / 25) false))))
            (Tree.witness (64 / 37) false))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 115) false)
              (Tree.witness (-50000000 / 38852541) true))
            (Tree.witness (-64 / 55) true))))
      (Tree.witness (-7 / 96) false))
    (Tree.split
      (Tree.witness (-16 / 15) true)
      (Tree.split
        (Tree.witness (-7 / 96) false)
        (Tree.split
          (Tree.witness (-96 / 11) false)
          (Tree.witness (-1 / 16) false)))))

private theorem cover4RRRLLRRLRLR : Exterior false true true (⟨(3 / 4), (1), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true true (⟨(3 / 4), (1), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 1 cover4RRRLLRRLRLRTree (by decide +kernel)


private theorem cover4RRRLLRRLRL : Exterior false true true (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(1 / 2), (3 / 4), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(3 / 4), (1), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 (hl.symm ▸ cover4RRRLLRRLRLL) (hr.symm ▸ cover4RRRLLRRLRLR)

private def cover4RRRLLRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) true)
                    (Tree.witness (96 / 61) false)))
                (Tree.witness (-50000000 / 38852541) true))
              (Tree.witness (-50000000 / 38852541) true))
            (Tree.witness (-50000000 / 38852541) true)))
        (Tree.split
          (Tree.witness (-13 / 32) true)
          (Tree.split
            (Tree.witness (-17 / 192) false)
            (Tree.witness (-91 / 192) true))))
      (Tree.split
        (Tree.witness (-50000000 / 38852541) true)
        (Tree.split
          (Tree.witness (-50000000 / 38852541) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) true)
                    (Tree.split
                      (Tree.witness (-13 / 192) false)
                      (Tree.witness (-50000000 / 38852541) true)))
                  (Tree.witness (-19 / 192) false))
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.witness (-17 / 192) false)))
              (Tree.witness (-7 / 96) false))
            (Tree.witness (-50000000 / 38852541) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) true)
        (Tree.witness (-11 / 96) false))
      (Tree.witness (-50000000 / 38852541) true)))

private theorem cover4RRRLLRRLRR : Exterior false true true (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true true (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 cover4RRRLLRRLRRTree (by decide +kernel)


private theorem cover4RRRLLRRLR : Exterior false true true (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover4RRRLLRRLRL) (hr.symm ▸ cover4RRRLLRRLRR)


private theorem cover4RRRLLRRL : Exterior false true true (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover4RRRLLRRLL) (hr.symm ▸ cover4RRRLLRRLR)

private def cover4RRRLLRRRTree : Tree :=
  (Tree.witness (-13 / 192) false)

private theorem cover4RRRLLRRR : Exterior false true true (⟨(1 / 2), (1), (1 / 2), (1), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false true true (⟨(1 / 2), (1), (1 / 2), (1), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) 3 cover4RRRLLRRRTree (by decide +kernel)


private theorem cover4RRRLLRR : Exterior false true true (⟨(1 / 2), (1), (1 / 2), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (1 / 2), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (1 / 2), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(1 / 2), (1), (1 / 2), (1), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(1 / 2), (1), (1 / 2), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover4RRRLLRRL) (hr.symm ▸ cover4RRRLLRRR)


private theorem cover4RRRLLR : Exterior false true true (⟨(1 / 2), (1), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(1 / 2), (1), (0), (1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(1 / 2), (1), (1 / 2), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(1 / 2), (1), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover4RRRLLRL) (hr.symm ▸ cover4RRRLLRR)


private theorem cover4RRRLL : Exterior false true true (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(0), (1 / 2), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(1 / 2), (1), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover4RRRLLL) (hr.symm ▸ cover4RRRLLR)

private def cover4RRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-29 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-17 / 32) true)
              (Tree.witness (-16 / 5) false))
            (Tree.split
              (Tree.witness (-1 / 2) true)
              (Tree.witness (-192 / 59) false))))
        (Tree.witness (-97 / 192) true))
      (Tree.witness (-101 / 192) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 71) true)
                (Tree.witness (-31 / 64) true))
              (Tree.witness (-64 / 47) true))
            (Tree.witness (-4 / 3) true))
          (Tree.witness (-192 / 61) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-15 / 32) true)
            (Tree.split
              (Tree.witness (-91 / 192) true)
              (Tree.split
                (Tree.witness (-96 / 71) true)
                (Tree.witness (-95 / 192) true))))
          (Tree.witness (-48 / 13) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (-23 / 48) true)
          (Tree.split
            (Tree.witness (-49 / 96) true)
            (Tree.split
              (Tree.witness (-35 / 64) true)
              (Tree.witness (-24 / 7) false))))
        (Tree.witness (-101 / 192) true))))

private theorem cover4RRRLRL : Exterior false true true (⟨(0), (1 / 2), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false true true (⟨(0), (1 / 2), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 cover4RRRLRLTree (by decide +kernel)

private def cover4RRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-15 / 32) true)
              (Tree.witness (-4 / 3) true))
            (Tree.witness (-96 / 71) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-16 / 11) true)
                (Tree.witness (-35 / 64) true))
              (Tree.witness (-16 / 11) true))
            (Tree.witness (-16 / 11) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-23 / 48) true)
            (Tree.split
              (Tree.witness (-95 / 192) true)
              (Tree.split
                (Tree.witness (-64 / 47) true)
                (Tree.witness (-1 / 2) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-55 / 96) true)
              (Tree.split
                (Tree.witness (-48 / 31) true)
                (Tree.witness (-37 / 64) true)))
            (Tree.witness (-192 / 121) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (-47 / 96) true)
          (Tree.split
            (Tree.witness (-107 / 192) true)
            (Tree.split
              (Tree.witness (-9 / 16) true)
              (Tree.split
                (Tree.witness (-16 / 11) true)
                (Tree.witness (-55 / 96) true)))))
        (Tree.witness (-103 / 192) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-64 / 47) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 143) true)
                (Tree.witness (-95 / 192) true))
              (Tree.witness (-96 / 71) true))
            (Tree.witness (-96 / 71) true))
          (Tree.witness (-192 / 127) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 139) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 67) true)
                (Tree.witness (-9 / 16) true))
              (Tree.witness (-24 / 17) true))
            (Tree.witness (-64 / 45) true)))
        (Tree.split
          (Tree.witness (-31 / 64) true)
          (Tree.split
            (Tree.witness (-9 / 16) true)
            (Tree.witness (-96 / 61) true))))))

private theorem cover4RRRLRR : Exterior false true true (⟨(1 / 2), (1), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false true true (⟨(1 / 2), (1), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 cover4RRRLRRTree (by decide +kernel)


private theorem cover4RRRLR : Exterior false true true (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(0), (1 / 2), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(1 / 2), (1), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover4RRRLRL) (hr.symm ▸ cover4RRRLRR)


private theorem cover4RRRL : Exterior false true true (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover4RRRLL) (hr.symm ▸ cover4RRRLR)

public theorem cover4RRRL_checked : Exterior false true true (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (-1), (1)⟩ : Box) := cover4RRRL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-1638027 / 6250000) true))))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-192 / 149) false))))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLLL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLLRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 149) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.witness (-50000000 / 38852541) false))
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (-192 / 149) false)
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (-50000000 / 38852541) false)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLLRLLLL : Exterior false true false (⟨(-23 / 128), (-367 / 2048), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (297 / 512), (595 / 1024), (33 / 128), (265 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-367 / 2048), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (297 / 512), (595 / 1024), (33 / 128), (265 / 1024)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLLRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLLRLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (-192 / 149) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (192 / 41) true))))
                (Tree.split
                  (Tree.witness (5 / 32) false)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (-192 / 149) false)))))))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-50000000 / 38852541) false)))
          (Tree.witness (5 / 32) false))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLLRLLLRL : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-393 / 1024), (-785 / 2048), (263 / 512), (527 / 1024), (297 / 512), (595 / 1024), (33 / 128), (265 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-183 / 1024), (-393 / 1024), (-785 / 2048), (263 / 512), (527 / 1024), (297 / 512), (595 / 1024), (33 / 128), (265 / 1024)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLLRLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLLRLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.witness (192 / 41) true))))
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (5 / 32) false))
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (192 / 41) true))
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (-192 / 149) false)
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (15679283 / 100000000) false)))))
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (25000000 / 5300587) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 149) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (25000000 / 5300587) true)))
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (-192 / 149) false))
            (Tree.witness (192 / 41) true))))
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (-192 / 149) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.witness (-50000000 / 38852541) false)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLLRLLLRR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-785 / 2048), (-49 / 128), (263 / 512), (527 / 1024), (297 / 512), (595 / 1024), (33 / 128), (265 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-183 / 1024), (-785 / 2048), (-49 / 128), (263 / 512), (527 / 1024), (297 / 512), (595 / 1024), (33 / 128), (265 / 1024)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLLRLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLLRLLLR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (297 / 512), (595 / 1024), (33 / 128), (265 / 1024)⟩ : Box) := by
  have hl : left (⟨(-367 / 2048), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (297 / 512), (595 / 1024), (33 / 128), (265 / 1024)⟩ : Box) 1 = (⟨(-367 / 2048), (-183 / 1024), (-393 / 1024), (-785 / 2048), (263 / 512), (527 / 1024), (297 / 512), (595 / 1024), (33 / 128), (265 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-367 / 2048), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (297 / 512), (595 / 1024), (33 / 128), (265 / 1024)⟩ : Box) 1 = (⟨(-367 / 2048), (-183 / 1024), (-785 / 2048), (-49 / 128), (263 / 512), (527 / 1024), (297 / 512), (595 / 1024), (33 / 128), (265 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-367 / 2048), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (297 / 512), (595 / 1024), (33 / 128), (265 / 1024)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLLRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLLRLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLLRLLL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (297 / 512), (595 / 1024), (33 / 128), (265 / 1024)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (297 / 512), (595 / 1024), (33 / 128), (265 / 1024)⟩ : Box) 0 = (⟨(-23 / 128), (-367 / 2048), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (297 / 512), (595 / 1024), (33 / 128), (265 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (297 / 512), (595 / 1024), (33 / 128), (265 / 1024)⟩ : Box) 0 = (⟨(-367 / 2048), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (297 / 512), (595 / 1024), (33 / 128), (265 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (297 / 512), (595 / 1024), (33 / 128), (265 / 1024)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLLRLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLLRLLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLLRLLR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (297 / 512), (595 / 1024), (265 / 1024), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (297 / 512), (595 / 1024), (265 / 1024), (133 / 512)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLLRLL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (297 / 512), (595 / 1024), (33 / 128), (133 / 512)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (297 / 512), (595 / 1024), (33 / 128), (133 / 512)⟩ : Box) 4 = (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (297 / 512), (595 / 1024), (33 / 128), (265 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (297 / 512), (595 / 1024), (33 / 128), (133 / 512)⟩ : Box) 4 = (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (297 / 512), (595 / 1024), (265 / 1024), (133 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (297 / 512), (595 / 1024), (33 / 128), (133 / 512)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLLRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-50000000 / 38852541) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-192 / 149) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (5 / 32) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (15679283 / 100000000) false))))))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.witness (15679283 / 100000000) false))))
                (Tree.witness (15679283 / 100000000) false))))
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-50000000 / 38852541) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (-192 / 149) false))
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-50000000 / 38852541) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.witness (-50000000 / 38852541) false)))))
            (Tree.witness (-192 / 149) false)))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLLRLR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (595 / 1024), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (595 / 1024), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLLRL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) 3 = (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (297 / 512), (595 / 1024), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) 3 = (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (595 / 1024), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.witness (-192 / 149) false)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-50000000 / 38852541) false))))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-50000000 / 38852541) false)))))
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-50000000 / 38852541) false))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLLRR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLLR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) 2 = (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) 2 = (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) 1 = (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) 1 = (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLLR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLL_checked : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLL
private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-17 / 64) true)
                  (Tree.witness (-119 / 192) true))
                (Tree.witness (-119 / 192) true))
              (Tree.witness (-119 / 192) true))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-59 / 96) true))
                (Tree.witness (-59 / 96) true))
              (Tree.witness (-59 / 96) true))
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-59 / 96) true))
              (Tree.witness (-59 / 96) true)))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-119 / 192) true))))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.witness (-59 / 96) true))
              (Tree.witness (-59 / 96) true)))
          (Tree.split
            (Tree.witness (-119 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.split
                      (Tree.witness (-119 / 192) true)
                      (Tree.witness (-1638027 / 6250000) true)))
                  (Tree.witness (-119 / 192) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-119 / 192) true))
                (Tree.witness (-119 / 192) true)))))
        (Tree.witness (-119 / 192) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (-17 / 64) true))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (-17 / 64) true)))
        (Tree.witness (-119 / 192) true))
      (Tree.witness (-119 / 192) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLLLLLLL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (17 / 32), (137 / 256), (39 / 64), (157 / 256), (9 / 32), (73 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (17 / 32), (137 / 256), (39 / 64), (157 / 256), (9 / 32), (73 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLLLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLLLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-119 / 192) true)))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.witness (-17 / 64) true))))
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.witness (-13 / 48) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-119 / 192) true)
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.witness (-59 / 96) true)
            (Tree.witness (-1638027 / 6250000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLLLLLLR : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (17 / 32), (137 / 256), (39 / 64), (157 / 256), (73 / 256), (37 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (17 / 32), (137 / 256), (39 / 64), (157 / 256), (73 / 256), (37 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLLLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLLLLLL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (17 / 32), (137 / 256), (39 / 64), (157 / 256), (9 / 32), (37 / 128)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (17 / 32), (137 / 256), (39 / 64), (157 / 256), (9 / 32), (37 / 128)⟩ : Box) 4 = (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (17 / 32), (137 / 256), (39 / 64), (157 / 256), (9 / 32), (73 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (17 / 32), (137 / 256), (39 / 64), (157 / 256), (9 / 32), (37 / 128)⟩ : Box) 4 = (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (17 / 32), (137 / 256), (39 / 64), (157 / 256), (73 / 256), (37 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (17 / 32), (137 / 256), (39 / 64), (157 / 256), (9 / 32), (37 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLLLLLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLLLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-119 / 192) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (29 / 192) false))
                (Tree.witness (-119 / 192) true)))
            (Tree.split
              (Tree.witness (29 / 192) false)
              (Tree.witness (-119 / 192) true)))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (29 / 192) false)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-119 / 192) true)
          (Tree.witness (-17 / 64) true))
        (Tree.split
          (Tree.witness (-59 / 96) true)
          (Tree.witness (-17 / 64) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-119 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-119 / 192) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-59 / 96) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.split
                  (Tree.witness (-59 / 96) true)
                  (Tree.split
                    (Tree.witness (-119 / 192) true)
                    (Tree.witness (-1638027 / 6250000) true)))))
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-59 / 96) true)
                  (Tree.split
                    (Tree.witness (-119 / 192) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-119 / 192) true)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (29 / 192) false)
              (Tree.witness (-119 / 192) true))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-119 / 192) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-119 / 192) true)
                    (Tree.witness (-1638027 / 6250000) true)))))
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-119 / 192) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (29 / 192) false))
                (Tree.witness (-119 / 192) true))))))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.witness (-119 / 192) true)))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.witness (-119 / 192) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLLLLLRLL : Exterior false true false (⟨(-11 / 64), (-87 / 512), (-47 / 128), (-93 / 256), (17 / 32), (137 / 256), (157 / 256), (79 / 128), (9 / 32), (73 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-87 / 512), (-47 / 128), (-93 / 256), (17 / 32), (137 / 256), (157 / 256), (79 / 128), (9 / 32), (73 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLLLLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLLLLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.witness (-119 / 192) true)
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-119 / 192) true))
            (Tree.witness (15679283 / 100000000) false)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-59 / 96) true)
        (Tree.witness (29 / 192) false))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLLLLLRLR : Exterior false true false (⟨(-87 / 512), (-43 / 256), (-47 / 128), (-93 / 256), (17 / 32), (137 / 256), (157 / 256), (79 / 128), (9 / 32), (73 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-87 / 512), (-43 / 256), (-47 / 128), (-93 / 256), (17 / 32), (137 / 256), (157 / 256), (79 / 128), (9 / 32), (73 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLLLLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLLLLLRL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (17 / 32), (137 / 256), (157 / 256), (79 / 128), (9 / 32), (73 / 256)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (17 / 32), (137 / 256), (157 / 256), (79 / 128), (9 / 32), (73 / 256)⟩ : Box) 0 = (⟨(-11 / 64), (-87 / 512), (-47 / 128), (-93 / 256), (17 / 32), (137 / 256), (157 / 256), (79 / 128), (9 / 32), (73 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (17 / 32), (137 / 256), (157 / 256), (79 / 128), (9 / 32), (73 / 256)⟩ : Box) 0 = (⟨(-87 / 512), (-43 / 256), (-47 / 128), (-93 / 256), (17 / 32), (137 / 256), (157 / 256), (79 / 128), (9 / 32), (73 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (17 / 32), (137 / 256), (157 / 256), (79 / 128), (9 / 32), (73 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLLLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLLLLLRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLLLLLRRTree : Tree :=
  (Tree.split
    (Tree.witness (-17 / 64) true)
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-119 / 192) true))
              (Tree.witness (-119 / 192) true))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.witness (-119 / 192) true))
            (Tree.witness (-1638027 / 6250000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLLLLLRR : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (17 / 32), (137 / 256), (157 / 256), (79 / 128), (73 / 256), (37 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (17 / 32), (137 / 256), (157 / 256), (79 / 128), (73 / 256), (37 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLLLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLLLLLR : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (17 / 32), (137 / 256), (157 / 256), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (17 / 32), (137 / 256), (157 / 256), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 4 = (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (17 / 32), (137 / 256), (157 / 256), (79 / 128), (9 / 32), (73 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (17 / 32), (137 / 256), (157 / 256), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 4 = (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (17 / 32), (137 / 256), (157 / 256), (79 / 128), (73 / 256), (37 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (17 / 32), (137 / 256), (157 / 256), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLLLLL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (17 / 32), (137 / 256), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (17 / 32), (137 / 256), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 3 = (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (17 / 32), (137 / 256), (39 / 64), (157 / 256), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (17 / 32), (137 / 256), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 3 = (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (17 / 32), (137 / 256), (157 / 256), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (17 / 32), (137 / 256), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLLLLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-119 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-48 / 37) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-119 / 192) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-59 / 96) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-64 / 49) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (-13 / 48) true)
            (Tree.witness (-59 / 96) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-119 / 192) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-60607241 / 100000000) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-48 / 37) false)
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-17 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 49) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-48 / 37) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-119 / 192) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-119 / 192) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLLLLR : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (137 / 256), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (137 / 256), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLLLL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 2 = (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (17 / 32), (137 / 256), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 2 = (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (137 / 256), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLLLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLLLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-119 / 192) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.witness (-119 / 192) true))
                  (Tree.witness (-119 / 192) true))
                (Tree.witness (-119 / 192) true))
              (Tree.witness (-13 / 48) true))))
        (Tree.witness (192 / 41) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.witness (-59 / 96) true)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.witness (-59 / 96) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.witness (-119 / 192) true)))))
        (Tree.witness (32 / 7) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLLLRLL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (39 / 64), (157 / 256), (9 / 32), (37 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (39 / 64), (157 / 256), (9 / 32), (37 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-59 / 96) true)
                    (Tree.split
                      (Tree.witness (-119 / 192) true)
                      (Tree.witness (-17 / 64) true)))
                  (Tree.witness (-119 / 192) true))
                (Tree.witness (-119 / 192) true))
              (Tree.witness (-119 / 192) true)))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-119 / 192) true)
                      (Tree.witness (-17 / 64) true))
                    (Tree.split
                      (Tree.witness (-119 / 192) true)
                      (Tree.witness (-17 / 64) true)))
                  (Tree.witness (-119 / 192) true))
                (Tree.witness (-59 / 96) true))
              (Tree.witness (-119 / 192) true))))
        (Tree.witness (-5 / 8) true))
      (Tree.witness (-119 / 192) true))
    (Tree.witness (-5 / 8) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLLLRLRL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (157 / 256), (79 / 128), (9 / 32), (73 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (157 / 256), (79 / 128), (9 / 32), (73 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLLLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLLLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.witness (32 / 7) true)))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (32 / 7) true))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.split
                  (Tree.witness (-59 / 96) true)
                  (Tree.split
                    (Tree.witness (-119 / 192) true)
                    (Tree.witness (-1638027 / 6250000) true))))))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.witness (-119 / 192) true))
              (Tree.witness (-119 / 192) true))
            (Tree.witness (-119 / 192) true))
          (Tree.witness (-13 / 48) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.witness (-64 / 49) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-119 / 192) true)
                    (Tree.witness (-17 / 64) true))
                  (Tree.split
                    (Tree.witness (-119 / 192) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-119 / 192) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-59 / 96) true)
                  (Tree.witness (-17 / 64) true))
                (Tree.witness (-119 / 192) true))
              (Tree.witness (-119 / 192) true)))
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.split
      (Tree.witness (32 / 7) true)
      (Tree.split
        (Tree.witness (32 / 7) true)
        (Tree.split
          (Tree.witness (-119 / 192) true)
          (Tree.witness (32 / 7) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLLLRLRRL : Exterior false true false (⟨(-11 / 64), (-87 / 512), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (157 / 256), (79 / 128), (73 / 256), (37 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-87 / 512), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (157 / 256), (79 / 128), (73 / 256), (37 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLLLRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLLLRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.witness (-119 / 192) true))
            (Tree.witness (-119 / 192) true))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.witness (-119 / 192) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-119 / 192) true))
              (Tree.witness (-119 / 192) true)))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-17 / 64) true)
            (Tree.witness (-59 / 96) true)))
        (Tree.split
          (Tree.witness (-119 / 192) true)
          (Tree.witness (-17 / 64) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (32 / 7) true)
        (Tree.split
          (Tree.witness (-119 / 192) true)
          (Tree.witness (32 / 7) true)))
      (Tree.witness (-119 / 192) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLLLRLRRR : Exterior false true false (⟨(-87 / 512), (-43 / 256), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (157 / 256), (79 / 128), (73 / 256), (37 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-87 / 512), (-43 / 256), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (157 / 256), (79 / 128), (73 / 256), (37 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLLLRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLLLRLRR : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (157 / 256), (79 / 128), (73 / 256), (37 / 128)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-43 / 256), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (157 / 256), (79 / 128), (73 / 256), (37 / 128)⟩ : Box) 0 = (⟨(-11 / 64), (-87 / 512), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (157 / 256), (79 / 128), (73 / 256), (37 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-43 / 256), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (157 / 256), (79 / 128), (73 / 256), (37 / 128)⟩ : Box) 0 = (⟨(-87 / 512), (-43 / 256), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (157 / 256), (79 / 128), (73 / 256), (37 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-43 / 256), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (157 / 256), (79 / 128), (73 / 256), (37 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLLLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLLLRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLLLRLR : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (157 / 256), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-43 / 256), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (157 / 256), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 4 = (⟨(-11 / 64), (-43 / 256), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (157 / 256), (79 / 128), (9 / 32), (73 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-43 / 256), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (157 / 256), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 4 = (⟨(-11 / 64), (-43 / 256), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (157 / 256), (79 / 128), (73 / 256), (37 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-43 / 256), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (157 / 256), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLLLRL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-43 / 256), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 3 = (⟨(-11 / 64), (-43 / 256), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (39 / 64), (157 / 256), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-43 / 256), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 3 = (⟨(-11 / 64), (-43 / 256), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (157 / 256), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-43 / 256), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLLLRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-59 / 96) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-13 / 48) true)
                    (Tree.witness (-119 / 192) true))
                  (Tree.witness (-119 / 192) true))))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-17 / 64) true)
                      (Tree.witness (-119 / 192) true)))
                  (Tree.witness (-59 / 96) true)))
              (Tree.split
                (Tree.witness (-119 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-13 / 48) true)
                      (Tree.witness (-119 / 192) true)))
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-119 / 192) true)))))
            (Tree.witness (-119 / 192) true))
          (Tree.witness (-59 / 96) true))
        (Tree.witness (-119 / 192) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLLLRR : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-93 / 256), (-23 / 64), (137 / 256), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-93 / 256), (-23 / 64), (137 / 256), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLLLR : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-93 / 256), (-23 / 64), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-43 / 256), (-93 / 256), (-23 / 64), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 2 = (⟨(-11 / 64), (-43 / 256), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-43 / 256), (-93 / 256), (-23 / 64), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 2 = (⟨(-11 / 64), (-43 / 256), (-93 / 256), (-23 / 64), (137 / 256), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-43 / 256), (-93 / 256), (-23 / 64), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLLL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 1 = (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 1 = (⟨(-11 / 64), (-43 / 256), (-93 / 256), (-23 / 64), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-119 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-119 / 192) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-17 / 64) true))
                (Tree.witness (-59 / 96) true)))
            (Tree.split
              (Tree.witness (-13 / 48) true)
              (Tree.witness (-59 / 96) true))))
        (Tree.split
          (Tree.witness (29 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-5 / 8) true)
                    (Tree.witness (-1638027 / 6250000) true)))))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (29 / 192) false)
                (Tree.witness (-119 / 192) true))))))
      (Tree.split
        (Tree.witness (-59 / 96) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.witness (-119 / 192) true))
              (Tree.witness (-119 / 192) true))
            (Tree.witness (-119 / 192) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-119 / 192) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-13 / 48) true)))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-13 / 48) true))
                  (Tree.split
                    (Tree.witness (-119 / 192) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-119 / 192) true))
              (Tree.witness (-119 / 192) true))
            (Tree.witness (-119 / 192) true))))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLLR : Exterior false true false (⟨(-43 / 256), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-43 / 256), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 0 = (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 0 = (⟨(-43 / 256), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.split
        (Tree.witness (32 / 7) true)
        (Tree.witness (-13 / 48) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-13 / 48) true)
              (Tree.witness (32 / 7) true))
            (Tree.split
              (Tree.witness (-13 / 48) true)
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.witness (-119 / 192) true))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-13 / 48) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-17 / 64) true)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (32 / 7) true)))
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-119 / 192) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-64 / 49) false)
                      (Tree.witness (-119 / 192) true))
                    (Tree.witness (-1638027 / 6250000) true)))))
            (Tree.split
              (Tree.witness (-13 / 48) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-119 / 192) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-13 / 48) true)
                        (Tree.witness (-119 / 192) true))
                      (Tree.witness (-119 / 192) true))
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.split
                  (Tree.witness (-59 / 96) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-13 / 48) true))))))
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLRL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (37 / 128), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (37 / 128), (19 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLRRTree : Tree :=
  (Tree.split
    (Tree.witness (-13 / 48) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (32 / 7) true))
            (Tree.split
              (Tree.witness (-13 / 48) true)
              (Tree.witness (32 / 7) true)))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.split
                    (Tree.witness (-59 / 96) true)
                    (Tree.witness (-1638027 / 6250000) true)))))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.split
                  (Tree.witness (-119 / 192) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))))))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-119 / 192) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-53 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.split
                  (Tree.witness (-119 / 192) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.split
                (Tree.split
                  (Tree.witness (-59 / 96) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (-59 / 96) true))
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLRR : Exterior false true false (⟨(-43 / 256), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (37 / 128), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-43 / 256), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (37 / 128), (19 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (37 / 128), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (37 / 128), (19 / 64)⟩ : Box) 0 = (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (37 / 128), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (37 / 128), (19 / 64)⟩ : Box) 0 = (⟨(-43 / 256), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (37 / 128), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (37 / 128), (19 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (19 / 64)⟩ : Box) 4 = (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (19 / 64)⟩ : Box) 4 = (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (37 / 128), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (19 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLLR)

public theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLL_checked : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (19 / 64)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLL
private def cover7LRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (96 / 71) false)
        (Tree.witness (192 / 167) false))
      (Tree.witness (95 / 96) false))
    (Tree.witness (95 / 96) false))

private theorem cover7LRRLLL : Exterior false false false (⟨(-1), (-1 / 2), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false false false (⟨(-1), (-1 / 2), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 cover7LRRLLLTree (by decide +kernel)

private def cover7LRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (96 / 71) false)
          (Tree.split
            (Tree.split
              (Tree.witness (13 / 64) false)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (96 / 73) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (48 / 35) false)
                  (Tree.split
                    (Tree.witness (192 / 131) false)
                    (Tree.witness (-47 / 64) true)))
                (Tree.split
                  (Tree.witness (3 / 16) false)
                  (Tree.split
                    (Tree.witness (32 / 23) false)
                    (Tree.witness (31 / 192) false))))
              (Tree.split
                (Tree.split
                  (Tree.witness (-65 / 96) true)
                  (Tree.split
                    (Tree.witness (32 / 23) false)
                    (Tree.witness (-71 / 96) true)))
                (Tree.witness (192 / 151) false)))
            (Tree.witness (4 / 3) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-17 / 24) true)
              (Tree.witness (-23 / 32) true))
            (Tree.witness (-35 / 48) true))))
      (Tree.split
        (Tree.witness (192 / 169) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (31 / 192) false)
              (Tree.witness (192 / 169) false))
            (Tree.witness (8 / 7) false))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (31 / 192) false)
              (Tree.witness (192 / 173) false))))))
    (Tree.split
      (Tree.split
        (Tree.witness (191 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-137 / 192) true)
                (Tree.witness (1) false))
              (Tree.witness (-23 / 32) true))
            (Tree.witness (15 / 16) false))
          (Tree.witness (-71 / 96) true)))
      (Tree.split
        (Tree.witness (59 / 64) false)
        (Tree.split
          (Tree.witness (29 / 32) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (47 / 48) false))
            (Tree.witness (173 / 192) false))))))

private theorem cover7LRRLLRL : Exterior false false false (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 cover7LRRLLRLTree (by decide +kernel)

private def cover7LRRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (191 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 49) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (11 / 12) false)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (15 / 16) false))
              (Tree.witness (85 / 96) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-3 / 4) true)
                (Tree.split
                  (Tree.witness (1) false)
                  (Tree.witness (-155 / 192) true)))
              (Tree.split
                (Tree.witness (-3 / 4) true)
                (Tree.witness (1) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (185 / 192) false)
                    (Tree.witness (-73 / 96) true))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (61 / 64) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-19 / 24) true)
                      (Tree.split
                        (Tree.witness (-151 / 192) true)
                        (Tree.witness (175 / 192) false)))
                    (Tree.witness (-79 / 96) true))))
              (Tree.split
                (Tree.split
                  (Tree.witness (175 / 192) false)
                  (Tree.witness (-49 / 64) true))
                (Tree.witness (89 / 96) false))))))
      (Tree.split
        (Tree.witness (59 / 64) false)
        (Tree.split
          (Tree.witness (175 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (3 / 16) false)
                  (Tree.split
                    (Tree.witness (185 / 192) false)
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.witness (1 / 6) false))
              (Tree.witness (173 / 192) false))
            (Tree.witness (95 / 96) false)))))
    (Tree.witness (31 / 32) false))

private theorem cover7LRRLLRR : Exterior false false false (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 cover7LRRLLRRTree (by decide +kernel)


private theorem cover7LRRLLR : Exterior false false false (⟨(-1 / 2), (0), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 2), (0), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover7LRRLLRL) (hr.symm ▸ cover7LRRLLRR)


private theorem cover7LRRLL : Exterior false false false (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(-1 / 2), (0), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover7LRRLLL) (hr.symm ▸ cover7LRRLLR)

public theorem cover7LRRLL_checked : Exterior false false false (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := cover7LRRLL

end CFM.Six.PhaseCover
