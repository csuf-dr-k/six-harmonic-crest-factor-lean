module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover0RRRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-103 / 192) true)
            (Tree.split
              (Tree.witness (-35 / 64) true)
              (Tree.witness (-50000000 / 18699419) false)))
          (Tree.split
            (Tree.witness (-101 / 192) true)
            (Tree.split
              (Tree.witness (-35 / 64) true)
              (Tree.split
                (Tree.witness (-50000000 / 18699419) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) false)
                    (Tree.split
                      (Tree.witness (-53 / 96) true)
                      (Tree.witness (-50000000 / 18699419) false)))
                  (Tree.witness (-60607241 / 100000000) true))))))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-37 / 64) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 71) false)
        (Tree.split
          (Tree.witness (-192 / 65) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-192 / 67) false))
            (Tree.witness (-64 / 23) false))))
      (Tree.split
        (Tree.split
          (Tree.witness (-47 / 96) true)
          (Tree.split
            (Tree.witness (-103 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) false)
                    (Tree.split
                      (Tree.witness (-53 / 96) true)
                      (Tree.witness (-50000000 / 18699419) false)))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-29 / 48) true))
              (Tree.split
                (Tree.witness (-50000000 / 18699419) false)
                (Tree.witness (-13 / 24) true)))))
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover0RRRLRLL : Exterior true true true (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true true true (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 cover0RRRLRLLTree (by decide +kernel)

private def cover0RRRLRLRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 18699419) false)
        (Tree.witness (-13 / 24) true))
      (Tree.witness (-50000000 / 18699419) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) false)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) false)
                  (Tree.witness (-33 / 64) true))
                (Tree.witness (-50000000 / 18699419) false))))
          (Tree.witness (-96 / 35) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-23 / 48) true)
            (Tree.split
              (Tree.witness (-101 / 192) true)
              (Tree.split
                (Tree.witness (-13 / 24) true)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) false)
                  (Tree.witness (-17 / 32) true)))))
          (Tree.witness (-109 / 192) true)))
      (Tree.witness (-50000000 / 18699419) false)))

private theorem cover0RRRLRLRLLLL : Exterior true true true (⟨(0), (1 / 4), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true true true (⟨(0), (1 / 4), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 1 cover0RRRLRLRLLLLTree (by decide +kernel)

private def cover0RRRLRLRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) false)
              (Tree.split
                (Tree.witness (-103 / 192) true)
                (Tree.witness (-50000000 / 18699419) false)))
            (Tree.split
              (Tree.witness (-25 / 192) false)
              (Tree.split
                (Tree.witness (-49 / 96) true)
                (Tree.witness (-50000000 / 18699419) false))))
          (Tree.witness (-37 / 64) true))
        (Tree.witness (-17 / 32) true))
      (Tree.witness (-50000000 / 18699419) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-31 / 64) true)
                (Tree.witness (-50000000 / 18699419) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) true)
                    (Tree.witness (-50000000 / 18699419) false))
                  (Tree.witness (-47 / 96) true))
                (Tree.witness (-50000000 / 18699419) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (-7 / 48) false)
                (Tree.witness (-50000000 / 18699419) false))
              (Tree.witness (-50000000 / 38852541) true)))
          (Tree.split
            (Tree.witness (-192 / 67) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-113 / 192) true)
                (Tree.witness (-192 / 71) false))
              (Tree.split
                (Tree.witness (-53 / 96) true)
                (Tree.witness (-96 / 35) false)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-49 / 96) true)
              (Tree.split
                (Tree.witness (-103 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) true)
                    (Tree.witness (-50000000 / 18699419) false))
                  (Tree.witness (-25 / 48) true))))
            (Tree.witness (-29 / 192) false))
          (Tree.witness (-55 / 96) true)))
      (Tree.split
        (Tree.witness (-50000000 / 18699419) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) false)
            (Tree.witness (-50000000 / 38852541) true))
          (Tree.witness (-96 / 35) false)))))

private theorem cover0RRRLRLRLLLR : Exterior true true true (⟨(1 / 4), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true true true (⟨(1 / 4), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 1 cover0RRRLRLRLLLRTree (by decide +kernel)


private theorem cover0RRRLRLRLLL : Exterior true true true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(0), (1 / 4), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover0RRRLRLRLLLL) (hr.symm ▸ cover0RRRLRLRLLLR)

private def cover0RRRLRLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (-48 / 17) false))
      (Tree.split
        (Tree.witness (-37 / 64) true)
        (Tree.witness (-192 / 67) false)))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (-3) false))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (-3) false))))

private theorem cover0RRRLRLRLLR : Exterior true true true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound true true true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 0 cover0RRRLRLRLLRTree (by decide +kernel)


private theorem cover0RRRLRLRLL : Exterior true true true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover0RRRLRLRLLL) (hr.symm ▸ cover0RRRLRLRLLR)

private def cover0RRRLRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-101 / 192) true)
        (Tree.split
          (Tree.witness (-53 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 2) false)
              (Tree.witness (-53 / 96) true))
            (Tree.witness (-13 / 24) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-17 / 32) true)
                (Tree.witness (-31 / 192) false))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.witness (-35 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-35 / 64) true)
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) false)
                      (Tree.witness (-13 / 24) true)))
                  (Tree.witness (101 / 192) false))
                (Tree.split
                  (Tree.witness (-29 / 192) false)
                  (Tree.split
                    (Tree.witness (-1 / 6) false)
                    (Tree.witness (-50000000 / 38852541) true))))
              (Tree.witness (-53 / 96) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-107 / 192) true)
                (Tree.witness (-35 / 192) false))
              (Tree.witness (-60607241 / 100000000) true))))))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover0RRRLRLRLR : Exterior true true true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) :=
  check_sound true true true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) 4 cover0RRRLRLRLRTree (by decide +kernel)


private theorem cover0RRRLRLRL : Exterior true true true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover0RRRLRLRLL) (hr.symm ▸ cover0RRRLRLRLR)

private def cover0RRRLRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (-64 / 23) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) false)
              (Tree.witness (-25 / 48) true))
            (Tree.witness (-192 / 71) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) false)
              (Tree.witness (29 / 64) false))
            (Tree.witness (-32 / 11) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 71) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-101 / 192) true)
                  (Tree.split
                    (Tree.witness (-9 / 16) true)
                    (Tree.split
                      (Tree.witness (-109 / 192) true)
                      (Tree.witness (85 / 192) false))))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.witness (-50000000 / 18699419) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (13 / 32) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-50000000 / 18699419) false)
                        (Tree.witness (-37 / 64) true))
                      (Tree.split
                        (Tree.witness (-50000000 / 18699419) false)
                        (Tree.witness (25 / 64) false)))
                    (Tree.witness (41 / 96) false)))
                (Tree.witness (-37 / 64) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-32 / 11) false)
              (Tree.split
                (Tree.witness (7 / 16) false)
                (Tree.witness (-55 / 96) true)))
            (Tree.split
              (Tree.witness (-50000000 / 18699419) false)
              (Tree.split
                (Tree.witness (5 / 12) false)
                (Tree.witness (-32 / 11) false))))))
      (Tree.split
        (Tree.witness (-64 / 19) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (-64 / 21) false))
          (Tree.witness (-96 / 29) false)))))

private theorem cover0RRRLRLRR : Exterior true true true (⟨(0), (1 / 2), (1 / 2), (1), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true true true (⟨(0), (1 / 2), (1 / 2), (1), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) 3 cover0RRRLRLRRTree (by decide +kernel)


private theorem cover0RRRLRLR : Exterior true true true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (1 / 2), (1), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover0RRRLRLRL) (hr.symm ▸ cover0RRRLRLRR)


private theorem cover0RRRLRL : Exterior true true true (⟨(0), (1 / 2), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(0), (1 / 2), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover0RRRLRLL) (hr.symm ▸ cover0RRRLRLR)

private def cover0RRRLRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-109 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-101 / 192) true)
                (Tree.witness (-64 / 25) false))
              (Tree.split
                (Tree.witness (-95 / 192) true)
                (Tree.split
                  (Tree.witness (-49 / 96) true)
                  (Tree.witness (-50000000 / 18699419) false))))
            (Tree.witness (-37 / 64) true))
          (Tree.witness (-103 / 192) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-5 / 32) false)
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-107 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-5 / 32) false)
                  (Tree.witness (-50000000 / 18699419) false))
                (Tree.witness (-50000000 / 18699419) false)))
            (Tree.witness (-192 / 67) false))
          (Tree.split
            (Tree.witness (-7 / 48) false)
            (Tree.witness (-55 / 96) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-1 / 2) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-33 / 64) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-50000000 / 38852541) true)
                      (Tree.witness (-33 / 64) true))
                    (Tree.witness (-95 / 192) true)))
                (Tree.witness (-25 / 192) false))
              (Tree.witness (-11 / 96) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-55 / 96) true)
                (Tree.split
                  (Tree.witness (-115 / 192) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) false)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-37 / 64) true))))
              (Tree.split
                (Tree.witness (-17 / 32) true)
                (Tree.split
                  (Tree.witness (-55 / 96) true)
                  (Tree.split
                    (Tree.witness (192 / 49) false)
                    (Tree.witness (-103 / 192) true))))))
          (Tree.split
            (Tree.witness (-7 / 48) false)
            (Tree.witness (-113 / 192) true))))
      (Tree.split
        (Tree.witness (-11 / 64) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-9 / 16) true)
                  (Tree.witness (-192 / 71) false))
                (Tree.split
                  (Tree.witness (-11 / 64) false)
                  (Tree.witness (-50000000 / 18699419) false)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-11 / 64) false)
                  (Tree.witness (-50000000 / 38852541) true))
                (Tree.witness (-50000000 / 38852541) true))))
          (Tree.witness (-11 / 64) false)))))

private theorem cover0RRRLRRLLLL : Exterior true true true (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true true true (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 0 cover0RRRLRRLLLLTree (by decide +kernel)

private def cover0RRRLRRLLLRTree : Tree :=
  (Tree.split
    (Tree.witness (-60607241 / 100000000) true)
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-48 / 17) false)))
              (Tree.split
                (Tree.witness (192 / 49) false)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-3) false))))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover0RRRLRRLLLR : Exterior true true true (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound true true true (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 0 cover0RRRLRRLLLRTree (by decide +kernel)


private theorem cover0RRRLRRLLL : Exterior true true true (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 = (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 = (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover0RRRLRRLLLL) (hr.symm ▸ cover0RRRLRRLLLR)

private def cover0RRRLRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-103 / 192) true)
      (Tree.witness (-11 / 64) false))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover0RRRLRRLLR : Exterior true true true (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) :=
  check_sound true true true (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) 4 cover0RRRLRRLLRTree (by decide +kernel)


private theorem cover0RRRLRRLL : Exterior true true true (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover0RRRLRRLLL) (hr.symm ▸ cover0RRRLRRLLR)

private def cover0RRRLRRLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) false)
          (Tree.witness (-96 / 35) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-33 / 64) true)
              (Tree.witness (-50000000 / 18699419) false))
            (Tree.split
              (Tree.witness (-31 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) false)
                  (Tree.witness (-17 / 32) true))
                (Tree.witness (-50000000 / 18699419) false))))
          (Tree.witness (-53 / 96) true)))
      (Tree.split
        (Tree.witness (-50000000 / 18699419) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) false)
            (Tree.witness (-50000000 / 38852541) true))
          (Tree.witness (-96 / 35) false))))
    (Tree.witness (-50000000 / 18699419) false))

private theorem cover0RRRLRRLRLLL : Exterior true true true (⟨(1 / 2), (3 / 4), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true true true (⟨(1 / 2), (3 / 4), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 1 cover0RRRLRRLRLLLTree (by decide +kernel)

private def cover0RRRLRRLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 13) true)
                  (Tree.witness (-107 / 192) true))
                (Tree.witness (-192 / 71) false))
              (Tree.witness (-50000000 / 18699419) false))
            (Tree.split
              (Tree.witness (192 / 53) false)
              (Tree.witness (-50000000 / 38852541) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-91 / 192) true)
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.witness (-47 / 96) true)))
              (Tree.witness (-96 / 77) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 96) false)
                (Tree.witness (-50000000 / 38852541) true))
              (Tree.witness (-50000000 / 38852541) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-53 / 96) true)
              (Tree.split
                (Tree.witness (-109 / 192) true)
                (Tree.witness (-64 / 23) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (-9 / 16) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) true)
                    (Tree.witness (-109 / 192) true))
                  (Tree.witness (-9 / 16) true)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) true)
                    (Tree.witness (-113 / 192) true))
                  (Tree.witness (-7 / 12) true))
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) true)
                    (Tree.witness (-113 / 192) true))))))))
      (Tree.split
        (Tree.witness (-50000000 / 38852541) true)
        (Tree.split
          (Tree.witness (-50000000 / 38852541) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 35) false)
                  (Tree.witness (-107 / 192) true))
                (Tree.witness (-64 / 49) true))
              (Tree.witness (-50000000 / 38852541) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.witness (-101 / 192) true))
                (Tree.witness (-50000000 / 38852541) true))
              (Tree.witness (-50000000 / 38852541) true))))))
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 18699419) false)
        (Tree.split
          (Tree.witness (-50000000 / 38852541) true)
          (Tree.split
            (Tree.witness (-64 / 23) false)
            (Tree.witness (-50000000 / 38852541) true))))
      (Tree.witness (-50000000 / 38852541) true)))

private theorem cover0RRRLRRLRLLR : Exterior true true true (⟨(3 / 4), (1), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true true true (⟨(3 / 4), (1), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 1 cover0RRRLRRLRLLRTree (by decide +kernel)


private theorem cover0RRRLRRLRLL : Exterior true true true (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(1 / 2), (3 / 4), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(3 / 4), (1), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover0RRRLRRLRLLL) (hr.symm ▸ cover0RRRLRRLRLLR)

private def cover0RRRLRRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 5) true)
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-16 / 5) false))
      (Tree.witness (-64 / 21) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (32 / 9) false)
          (Tree.witness (-113 / 192) true))
        (Tree.split
          (Tree.witness (-32) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-9 / 16) true)
                (Tree.witness (-192 / 67) false))
              (Tree.split
                (Tree.witness (-64) true)
                (Tree.witness (-3) false)))
            (Tree.witness (-96) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 67) false)
            (Tree.witness (192 / 59) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-3) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-192 / 65) false))
                (Tree.witness (-3) false)))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (64 / 21) false))))
        (Tree.witness (-3) false))))

private theorem cover0RRRLRRLRLR : Exterior true true true (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound true true true (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 0 cover0RRRLRRLRLRTree (by decide +kernel)


private theorem cover0RRRLRRLRL : Exterior true true true (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 = (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 = (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover0RRRLRRLRLL) (hr.symm ▸ cover0RRRLRRLRLR)

private def cover0RRRLRRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-103 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-33 / 64) true)
              (Tree.split
                (Tree.witness (-33 / 64) true)
                (Tree.split
                  (Tree.witness (-1 / 2) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) false)
                    (Tree.witness (-101 / 192) true)))))
            (Tree.witness (-37 / 64) true))
          (Tree.witness (-9 / 16) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-101 / 192) true)
                (Tree.witness (-7 / 48) false))
              (Tree.witness (-5 / 32) false))
            (Tree.witness (-55 / 96) true))
          (Tree.witness (-35 / 64) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) false)
              (Tree.witness (-50000000 / 38852541) true))
            (Tree.witness (-64 / 23) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-107 / 192) true)
                (Tree.split
                  (Tree.witness (-13 / 24) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) true)
                    (Tree.witness (-9 / 16) true))))
              (Tree.witness (-31 / 192) false))
            (Tree.witness (-60607241 / 100000000) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-13 / 96) false)
            (Tree.witness (-113 / 192) true))
          (Tree.witness (-55 / 96) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-15 / 32) true)
                (Tree.split
                  (Tree.witness (-9 / 64) false)
                  (Tree.witness (-50000000 / 38852541) true)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) true)
                    (Tree.witness (-25 / 48) true))
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) true)
                    (Tree.split
                      (Tree.witness (-50000000 / 38852541) true)
                      (Tree.witness (-35 / 64) true))))
                (Tree.witness (-50000000 / 38852541) true)))
            (Tree.split
              (Tree.witness (-53 / 96) true)
              (Tree.split
                (Tree.witness (-53 / 96) true)
                (Tree.split
                  (Tree.witness (-53 / 96) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) true)
                    (Tree.witness (-55 / 96) true))))))
          (Tree.split
            (Tree.split
              (Tree.witness (-103 / 192) true)
              (Tree.witness (-29 / 192) false))
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.split
        (Tree.witness (-11 / 64) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) true)
            (Tree.split
              (Tree.witness (-3) false)
              (Tree.witness (-4 / 3) true)))
          (Tree.witness (-11 / 64) false)))))

private theorem cover0RRRLRRLRRL : Exterior true true true (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) :=
  check_sound true true true (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 0 cover0RRRLRRLRRLTree (by decide +kernel)

private def cover0RRRLRRLRRRTree : Tree :=
  (Tree.split
    (Tree.witness (-29 / 48) true)
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 21) false)
              (Tree.split
                (Tree.witness (-9 / 16) true)
                (Tree.witness (-64 / 21) false)))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover0RRRLRRLRRR : Exterior true true true (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) :=
  check_sound true true true (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 0 cover0RRRLRRLRRRTree (by decide +kernel)


private theorem cover0RRRLRRLRR : Exterior true true true (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) 4 = (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) 4 = (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover0RRRLRRLRRL) (hr.symm ▸ cover0RRRLRRLRRR)


private theorem cover0RRRLRRLR : Exterior true true true (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover0RRRLRRLRL) (hr.symm ▸ cover0RRRLRRLRR)


private theorem cover0RRRLRRL : Exterior true true true (⟨(1 / 2), (1), (0), (1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(1 / 2), (1), (0), (1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover0RRRLRRLL) (hr.symm ▸ cover0RRRLRRLR)

private def cover0RRRLRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-5 / 32) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-115 / 192) true)
                (Tree.split
                  (Tree.witness (-29 / 48) true)
                  (Tree.witness (-64 / 23) false)))
              (Tree.witness (-17 / 96) false)))
          (Tree.witness (-17 / 96) false))
        (Tree.split
          (Tree.witness (-192 / 71) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-29 / 192) false)
                (Tree.witness (-50000000 / 38852541) true))
              (Tree.witness (-50000000 / 38852541) true))
            (Tree.split
              (Tree.witness (-64 / 23) false)
              (Tree.split
                (Tree.witness (-11 / 64) false)
                (Tree.split
                  (Tree.witness (-19 / 96) false)
                  (Tree.witness (-50000000 / 38852541) true)))))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-9 / 16) true)
                  (Tree.witness (-50000000 / 38852541) true))
                (Tree.witness (-48 / 37) true))
              (Tree.witness (-50000000 / 38852541) true)))
          (Tree.witness (-11 / 64) false))
        (Tree.split
          (Tree.witness (-50000000 / 38852541) true)
          (Tree.split
            (Tree.witness (-50000000 / 38852541) true)
            (Tree.split
              (Tree.witness (-192 / 67) false)
              (Tree.witness (-50000000 / 38852541) true))))))
    (Tree.split
      (Tree.split
        (Tree.witness (-35 / 192) false)
        (Tree.split
          (Tree.witness (-50000000 / 38852541) true)
          (Tree.witness (-17 / 96) false)))
      (Tree.witness (-96 / 71) true)))

private theorem cover0RRRLRRRLLL : Exterior true true true (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true true true (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 0 cover0RRRLRRRLLLTree (by decide +kernel)

private def cover0RRRLRRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.witness (-96 / 31) false)
        (Tree.witness (-113 / 192) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-64 / 21) false)))
            (Tree.split
              (Tree.witness (-19 / 32) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-64 / 49) true))))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-192 / 59) false)))

private theorem cover0RRRLRRRLLRL : Exterior true true true (⟨(1 / 2), (3 / 4), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound true true true (⟨(1 / 2), (3 / 4), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 1 cover0RRRLRRRLLRLTree (by decide +kernel)

private def cover0RRRLRRRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (-19 / 96) false))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 31) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.witness (-19 / 32) true))
                (Tree.witness (-50000000 / 38852541) true))
              (Tree.witness (-50000000 / 38852541) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-192 / 65) false)))
            (Tree.witness (32 / 9) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-48 / 37) true)))
            (Tree.witness (-19 / 96) false))
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-48 / 37) true))
              (Tree.witness (-96 / 73) true))
            (Tree.witness (-4 / 3) true))
          (Tree.split
            (Tree.witness (-21 / 32) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-192 / 143) true)))))
        (Tree.split
          (Tree.witness (-7 / 32) false)
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 59) false)
              (Tree.witness (-50000000 / 38852541) true))
            (Tree.witness (-50000000 / 38852541) true)))
        (Tree.split
          (Tree.witness (-192 / 143) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-192 / 61) false))
              (Tree.witness (-32 / 9) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-96 / 73) true))
              (Tree.witness (-48 / 35) true)))))))

private theorem cover0RRRLRRRLLRR : Exterior true true true (⟨(3 / 4), (1), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound true true true (⟨(3 / 4), (1), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 1 cover0RRRLRRRLLRRTree (by decide +kernel)


private theorem cover0RRRLRRRLLR : Exterior true true true (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 0 = (⟨(1 / 2), (3 / 4), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 0 = (⟨(3 / 4), (1), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 0 (hl.symm ▸ cover0RRRLRRRLLRL) (hr.symm ▸ cover0RRRLRRRLLRR)


private theorem cover0RRRLRRRLL : Exterior true true true (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 = (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 = (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover0RRRLRRRLLL) (hr.symm ▸ cover0RRRLRRRLLR)

private def cover0RRRLRRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-11 / 64) false)
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.witness (-7 / 32) false)))

private theorem cover0RRRLRRRLR : Exterior true true true (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) :=
  check_sound true true true (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) 4 cover0RRRLRRRLRTree (by decide +kernel)


private theorem cover0RRRLRRRL : Exterior true true true (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover0RRRLRRRLL) (hr.symm ▸ cover0RRRLRRRLR)

private def cover0RRRLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) true)
      (Tree.witness (-96 / 31) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1 / 6) false)
                      (Tree.witness (-50000000 / 18699419) false))
                    (Tree.witness (-50000000 / 38852541) true))
                  (Tree.witness (-50000000 / 38852541) true))
                (Tree.witness (-32 / 11) false))
              (Tree.witness (-35 / 192) false))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1 / 6) false)
                      (Tree.split
                        (Tree.witness (-50000000 / 38852541) true)
                        (Tree.witness (-31 / 192) false)))
                    (Tree.witness (-50000000 / 38852541) true))
                  (Tree.witness (-11 / 64) false))
                (Tree.split
                  (Tree.witness (-3) false)
                  (Tree.witness (-37 / 192) false)))))
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 73) true)
              (Tree.split
                (Tree.witness (-1 / 6) false)
                (Tree.witness (-19 / 96) false)))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) true)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.split
                  (Tree.witness (-64 / 21) false)
                  (Tree.witness (-50000000 / 38852541) true))))))
        (Tree.split
          (Tree.split
            (Tree.witness (-17 / 96) false)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) true)
              (Tree.witness (-3 / 16) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) true)
              (Tree.witness (-13 / 64) false))
            (Tree.witness (-50000000 / 38852541) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-7 / 12) true)
            (Tree.witness (-96 / 29) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 61) false)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-192 / 59) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-16 / 5) false)
                  (Tree.witness (-5 / 24) false))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.split
              (Tree.witness (-96 / 31) false)
              (Tree.split
                (Tree.witness (-5 / 24) false)
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 19) false)
              (Tree.witness (-47 / 192) false))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) true)
              (Tree.split
                (Tree.witness (-41 / 192) false)
                (Tree.witness (-192 / 55) false))))))))

private theorem cover0RRRLRRRR : Exterior true true true (⟨(1 / 2), (1), (1 / 2), (1), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true true true (⟨(1 / 2), (1), (1 / 2), (1), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) 3 cover0RRRLRRRRTree (by decide +kernel)


private theorem cover0RRRLRRR : Exterior true true true (⟨(1 / 2), (1), (1 / 2), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (1 / 2), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (1 / 2), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(1 / 2), (1), (1 / 2), (1), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(1 / 2), (1), (1 / 2), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover0RRRLRRRL) (hr.symm ▸ cover0RRRLRRRR)


private theorem cover0RRRLRR : Exterior true true true (⟨(1 / 2), (1), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(1 / 2), (1), (0), (1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(1 / 2), (1), (1 / 2), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(1 / 2), (1), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover0RRRLRRL) (hr.symm ▸ cover0RRRLRRR)


private theorem cover0RRRLR : Exterior true true true (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(0), (1 / 2), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(1 / 2), (1), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover0RRRLRL) (hr.symm ▸ cover0RRRLRR)

public theorem cover0RRRLR_checked : Exterior true true true (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := cover0RRRLR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (133 / 512), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (133 / 512), (67 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLRTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLR_checked : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (133 / 512), (67 / 256)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRRTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRR_checked : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (-60607241 / 100000000) true)))
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-60607241 / 100000000) true)))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-60607241 / 100000000) true)
                            (Tree.witness (-1638027 / 6250000) true))
                          (Tree.split
                            (Tree.witness (15679283 / 100000000) false)
                            (Tree.witness (-1638027 / 6250000) true)))))
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-60607241 / 100000000) true))))
                  (Tree.witness (-1638027 / 6250000) true)))))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (15679283 / 100000000) false))))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.split
                              (Tree.witness (-1638027 / 6250000) true)
                              (Tree.split
                                (Tree.witness (25000000 / 5300587) true)
                                (Tree.witness (-60607241 / 100000000) true)))
                            (Tree.witness (15679283 / 100000000) false))
                          (Tree.witness (-1638027 / 6250000) true))
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (-1638027 / 6250000) true)))))
                  (Tree.witness (5 / 32) false))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (25000000 / 5300587) true))))
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (15679283 / 100000000) false)))
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (5 / 32) false)
                (Tree.witness (-1638027 / 6250000) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (15679283 / 100000000) false)))))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRRL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRRRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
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
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-60607241 / 100000000) true))))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRRRLLLLL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-181 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRRRLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRRRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-60607241 / 100000000) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRRRLLLLR : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-197 / 512), (-393 / 1024), (527 / 1024), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-181 / 1024), (-197 / 512), (-393 / 1024), (527 / 1024), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRRRLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRRRLLLL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-181 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) 2 = (⟨(-91 / 512), (-181 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-181 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) 2 = (⟨(-91 / 512), (-181 / 1024), (-197 / 512), (-393 / 1024), (527 / 1024), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-181 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRRRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRRRLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRRRLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.witness (25000000 / 5300587) true))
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
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRRRLLLRLL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (33 / 128), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-181 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (33 / 128), (133 / 512)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRRRLLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRRRLLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (5 / 32) false))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-1638027 / 6250000) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRRRLLLRLR : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-181 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRRRLLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRRRLLLRL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-181 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) 3 = (⟨(-91 / 512), (-181 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-181 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) 3 = (⟨(-91 / 512), (-181 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-181 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRRRLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRRRLLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRRRLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true)))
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
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRRRLLLRR : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-181 / 1024), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRRRLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRRRLLLR : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-181 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) 2 = (⟨(-91 / 512), (-181 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-181 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) 2 = (⟨(-91 / 512), (-181 / 1024), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-181 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRRRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRRRLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRRRLLL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-181 / 1024), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) 1 = (⟨(-91 / 512), (-181 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-181 / 1024), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) 1 = (⟨(-91 / 512), (-181 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-181 / 1024), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRRRLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (15679283 / 100000000) false))))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRRRLLR : Exterior false true false (⟨(-181 / 1024), (-45 / 256), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-181 / 1024), (-45 / 256), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRRRLL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) 0 = (⟨(-91 / 512), (-181 / 1024), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) 0 = (⟨(-181 / 1024), (-45 / 256), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (-1638027 / 6250000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRRRLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (133 / 512), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (133 / 512), (67 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRRRL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (67 / 256)⟩ : Box) 4 = (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (67 / 256)⟩ : Box) 4 = (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (67 / 256)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-1638027 / 6250000) true))))))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRRRRLLL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-181 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRRRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRRRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true)))))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (15679283 / 100000000) false))))))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRRRRLLRL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-181 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRRRRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRRRRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true)))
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
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true))))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (5 / 32) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRRRRLLRR : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-181 / 1024), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRRRRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRRRRLLR : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-181 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) 2 = (⟨(-91 / 512), (-181 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-181 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) 2 = (⟨(-91 / 512), (-181 / 1024), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-181 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRRRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRRRRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRRRRLL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-181 / 1024), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) 1 = (⟨(-91 / 512), (-181 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-181 / 1024), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) 1 = (⟨(-91 / 512), (-181 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-181 / 1024), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRRRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRRRRLRTree : Tree :=
  (Tree.witness (5 / 32) false)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRRRRLR : Exterior false true false (⟨(-181 / 1024), (-45 / 256), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-181 / 1024), (-45 / 256), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRRRRL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) 0 = (⟨(-91 / 512), (-181 / 1024), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) 0 = (⟨(-181 / 1024), (-45 / 256), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-1638027 / 6250000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRRRRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRRRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 4 = (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 4 = (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 3 = (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 3 = (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 2 = (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 2 = (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 1 = (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 1 = (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLRR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLR_checked : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLR
private def cover5LLRRRRRRRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (-192 / 145) false)
                  (Tree.witness (-33 / 64) true)))
              (Tree.witness (-192 / 143) false))
            (Tree.witness (-50000000 / 38852541) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.witness (-79 / 192) true))
              (Tree.witness (-96 / 35) true))
            (Tree.witness (-50000000 / 18699419) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-7 / 12) true)
                        (Tree.split
                          (Tree.witness (-60607241 / 100000000) true)
                          (Tree.split
                            (Tree.witness (-192 / 143) false)
                            (Tree.witness (-59 / 96) true))))
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-60607241 / 100000000) true)))))
    (Tree.split
      (Tree.witness (-48 / 37) false)
      (Tree.split
        (Tree.witness (-192 / 145) false)
        (Tree.split
          (Tree.witness (-48 / 17) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 67) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-125 / 192) true)
                        (Tree.witness (-192 / 139) false))
                      (Tree.witness (-60607241 / 100000000) true)))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-127 / 192) true)
                        (Tree.split
                          (Tree.witness (-60607241 / 100000000) true)
                          (Tree.split
                            (Tree.witness (-192 / 65) true)
                            (Tree.witness (-11 / 16) true))))
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-60607241 / 100000000) true))))
              (Tree.split
                (Tree.witness (-45 / 64) true)
                (Tree.split
                  (Tree.witness (-48 / 35) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-17 / 24) true)
                          (Tree.split
                            (Tree.witness (-192 / 65) true)
                            (Tree.witness (-65 / 96) true)))
                        (Tree.witness (5 / 48) false))
                      (Tree.witness (-11 / 16) true))
                    (Tree.witness (-137 / 192) true)))))
            (Tree.witness (-192 / 143) false))))))

private theorem cover5LLRRRRRRRLRLR : Exterior false true false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (3 / 4), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (3 / 4), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 3 cover5LLRRRRRRRLRLRTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLR_checked : Exterior false true false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (3 / 4), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := cover5LLRRRRRRRLRLR
private def cover5RLRRRLRLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 47) false)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (64 / 31) false)))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.witness (48 / 7) true)
            (Tree.split
              (Tree.witness (23 / 192) false)
              (Tree.witness (25 / 192) false))))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (48 / 25) false))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (48 / 25) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (24 / 13) false)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-55 / 192) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (24 / 13) false))))
          (Tree.witness (64 / 35) false))
        (Tree.split
          (Tree.split
            (Tree.witness (48 / 25) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (48 / 25) false))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (192 / 107) false)))))

private theorem cover5RLRRRLRLLLLLL : Exterior false true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 cover5RLRRRLRLLLLLLTree (by decide +kernel)

private def cover5RLRRRLRLLLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (11 / 96) false)
          (Tree.witness (-35 / 64) true))
        (Tree.witness (7 / 64) false))
      (Tree.witness (3 / 32) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-79 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-1 / 2) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-43 / 96) true)
                (Tree.witness (-89 / 192) true))
              (Tree.witness (-15 / 32) true)))
          (Tree.witness (-17 / 32) true)))
      (Tree.witness (19 / 192) false)))

private theorem cover5RLRRRLRLLLLLRL : Exterior false true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 4), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 4), (0), (1 / 2)⟩ : Box) 4 cover5RLRRRLRLLLLLRLTree (by decide +kernel)

private def cover5RLRRRLRLLLLLRRLTree : Tree :=
  (Tree.witness (11 / 96) false)

private theorem cover5RLRRRLRLLLLLRRL : Exterior false true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 0 cover5RLRRRLRLLLLLRRLTree (by decide +kernel)

private def cover5RLRRRLRLLLLLRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-7 / 24) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-5 / 16) true)
                (Tree.witness (1 / 8) false))
              (Tree.split
                (Tree.witness (-7 / 16) true)
                (Tree.witness (1 / 8) false))))
          (Tree.witness (5 / 48) false))
        (Tree.witness (-35 / 96) true))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (23 / 192) false)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-73 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-33 / 64) true)
                (Tree.split
                  (Tree.witness (7 / 64) false)
                  (Tree.witness (-15 / 32) true)))
              (Tree.witness (-53 / 96) true)))
          (Tree.witness (3 / 32) false))
        (Tree.witness (-11 / 24) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 8) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-41 / 96) true))
                (Tree.witness (23 / 192) false)))
            (Tree.split
              (Tree.witness (11 / 96) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-31 / 64) true))
                (Tree.witness (7 / 64) false))))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-21 / 64) true))))

private theorem cover5RLRRRLRLLLLLRRRLL : Exterior false true false (⟨(0), (1 / 8), (-1 / 2), (-3 / 8), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 8), (-1 / 2), (-3 / 8), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) 2 cover5RLRRRLRLLLLLRRRLLTree (by decide +kernel)

private def cover5RLRRRLRLLLLLRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (3 / 32) false))
        (Tree.witness (24 / 13) false))
      (Tree.split
        (Tree.witness (23 / 192) false)
        (Tree.witness (96 / 55) false)))
    (Tree.split
      (Tree.witness (-23 / 48) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (7 / 64) false)
              (Tree.split
                (Tree.witness (-19 / 32) true)
                (Tree.witness (5 / 48) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (5 / 48) false))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (1 / 12) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-21 / 64) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (19 / 192) false))
                  (Tree.witness (25000000 / 5300587) true)))))
          (Tree.split
            (Tree.split
              (Tree.witness (5 / 48) false)
              (Tree.split
                (Tree.witness (-101 / 192) true)
                (Tree.witness (3 / 32) false)))
            (Tree.split
              (Tree.witness (19 / 192) false)
              (Tree.split
                (Tree.witness (-109 / 192) true)
                (Tree.witness (17 / 192) false))))))))

private theorem cover5RLRRRLRLLLLLRRRLR : Exterior false true false (⟨(0), (1 / 8), (-3 / 8), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 8), (-3 / 8), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) 2 cover5RLRRRLRLLLLLRRRLRTree (by decide +kernel)


private theorem cover5RLRRRLRLLLLLRRRL : Exterior false true false (⟨(0), (1 / 8), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 8), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) 1 = (⟨(0), (1 / 8), (-1 / 2), (-3 / 8), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 8), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) 1 = (⟨(0), (1 / 8), (-3 / 8), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 8), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover5RLRRRLRLLLLLRRRLL) (hr.symm ▸ cover5RLRRRLRLLLLLRRRLR)

private def cover5RLRRRLRLLLLLRRRRTree : Tree :=
  (Tree.witness (5 / 48) false)

private theorem cover5RLRRRLRLLLLLRRRR : Exterior false true false (⟨(1 / 8), (1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(1 / 8), (1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) 1 cover5RLRRRLRLLLLLRRRRTree (by decide +kernel)


private theorem cover5RLRRRLRLLLLLRRR : Exterior false true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) 0 = (⟨(0), (1 / 8), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) 0 = (⟨(1 / 8), (1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover5RLRRRLRLLLLLRRRL) (hr.symm ▸ cover5RLRRRLRLLLLLRRRR)


private theorem cover5RLRRRLRLLLLLRR : Exterior false true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) 4 = (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) 4 = (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover5RLRRRLRLLLLLRRL) (hr.symm ▸ cover5RLRRRLRLLLLLRRR)


private theorem cover5RLRRRLRLLLLLR : Exterior false true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 = (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 4), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 = (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover5RLRRRLRLLLLLRL) (hr.symm ▸ cover5RLRRRLRLLLLLRR)


private theorem cover5RLRRRLRLLLLL : Exterior false true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 = (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 = (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover5RLRRRLRLLLLLL) (hr.symm ▸ cover5RLRRRLRLLLLLR)

private def cover5RLRRRLRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 9) true)
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 7) true)
              (Tree.witness (5 / 48) false))
            (Tree.witness (64 / 9) true)))
        (Tree.witness (96 / 17) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 29) true)
              (Tree.split
                (Tree.witness (192 / 29) true)
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.witness (32 / 17) false)))
    (Tree.split
      (Tree.split
        (Tree.witness (-107 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-35 / 64) true))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.witness (7 / 96) false)
            (Tree.witness (192 / 37) true))))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (-101 / 192) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (192 / 41) true))))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (5 / 64) false)
                  (Tree.witness (192 / 101) false))
                (Tree.witness (3 / 32) false))
              (Tree.witness (7 / 96) false))
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-60607241 / 100000000) true)))))))

private theorem cover5RLRRRLRLLLLR : Exterior false true false (⟨(0), (1 / 4), (-1 / 4), (0), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 4), (-1 / 4), (0), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 cover5RLRRRLRLLLLRTree (by decide +kernel)


private theorem cover5RLRRRLRLLLL : Exterior false true false (⟨(0), (1 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 = (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 = (⟨(0), (1 / 4), (-1 / 4), (0), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover5RLRRRLRLLLLL) (hr.symm ▸ cover5RLRRRLRLLLLR)

private def cover5RLRRRLRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (96 / 49) false))
        (Tree.witness (23 / 192) false))
      (Tree.witness (17 / 192) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (48 / 7) true)
                (Tree.witness (19 / 192) false)))
            (Tree.witness (19 / 192) false))
          (Tree.witness (192 / 95) false))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (192 / 101) false)))
      (Tree.split
        (Tree.witness (1 / 12) false)
        (Tree.witness (17 / 192) false))))

private theorem cover5RLRRRLRLLLR : Exterior false true false (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 cover5RLRRRLRLLLRTree (by decide +kernel)


private theorem cover5RLRRRLRLLL : Exterior false true false (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(0), (1 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover5RLRRRLRLLLL) (hr.symm ▸ cover5RLRRRLRLLLR)

private def cover5RLRRRLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (24 / 13) false)
        (Tree.split
          (Tree.witness (-11 / 24) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-31 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-77 / 192) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-17 / 48) true)
                        (Tree.witness (5 / 48) false))
                      (Tree.witness (-25 / 64) true)))
                  (Tree.witness (-37 / 96) true))
                (Tree.split
                  (Tree.witness (64 / 35) false)
                  (Tree.split
                    (Tree.witness (-49 / 96) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-71 / 192) true)
                        (Tree.witness (13 / 192) false))
                      (Tree.witness (-29 / 64) true))))))
            (Tree.witness (-41 / 96) true))))
      (Tree.witness (192 / 109) false))
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 103) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-83 / 192) true)
              (Tree.witness (1 / 24) false))
            (Tree.witness (-29 / 64) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (96 / 53) false)
                    (Tree.split
                      (Tree.witness (1 / 12) false)
                      (Tree.witness (16 / 9) false)))
                  (Tree.split
                    (Tree.witness (-27 / 64) true)
                    (Tree.split
                      (Tree.witness (13 / 192) false)
                      (Tree.witness (-13 / 32) true))))
                (Tree.split
                  (Tree.witness (64 / 35) false)
                  (Tree.witness (1 / 16) false)))
              (Tree.witness (13 / 192) false))
            (Tree.split
              (Tree.witness (-35 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 107) false)
                  (Tree.witness (-13 / 32) true))
                (Tree.witness (16 / 9) false))))))
      (Tree.witness (192 / 109) false)))

private theorem cover5RLRRRLRLLR : Exterior false true false (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 0 cover5RLRRRLRLLRTree (by decide +kernel)


private theorem cover5RLRRRLRLL : Exterior false true false (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover5RLRRRLRLLL) (hr.symm ▸ cover5RLRRRLRLLR)

private def cover5RLRRRLRLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.witness (31 / 192) false)
            (Tree.split
              (Tree.witness (16 / 9) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (64 / 35) false))
                (Tree.witness (15679283 / 100000000) false))))
          (Tree.witness (15679283 / 100000000) false)))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (-59 / 192) true)
                    (Tree.witness (5 / 48) false)))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (25 / 192) false)
                        (Tree.split
                          (Tree.witness (64 / 37) false)
                          (Tree.witness (15679283 / 100000000) false)))
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.witness (19 / 192) false)))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (19 / 192) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (5 / 48) false)
                            (Tree.witness (-17 / 48) true))
                          (Tree.witness (7 / 64) false))
                        (Tree.split
                          (Tree.split
                            (Tree.witness (7 / 64) false)
                            (Tree.witness (-73 / 192) true))
                          (Tree.split
                            (Tree.witness (15679283 / 100000000) false)
                            (Tree.witness (-65 / 192) true))))
                      (Tree.split
                        (Tree.split
                          (Tree.witness (25000000 / 5300587) true)
                          (Tree.witness (11 / 96) false))
                        (Tree.split
                          (Tree.split
                            (Tree.split
                              (Tree.witness (32 / 7) true)
                              (Tree.witness (17 / 192) false))
                            (Tree.witness (48 / 11) true))
                          (Tree.split
                            (Tree.witness (19 / 192) false)
                            (Tree.split
                              (Tree.witness (192 / 43) true)
                              (Tree.witness (3 / 32) false))))))
                    (Tree.witness (17 / 192) false)))
                (Tree.witness (19 / 192) false))))
          (Tree.witness (3 / 32) false)))
      (Tree.witness (15679283 / 100000000) false)))

private theorem cover5RLRRRLRLRLLL : Exterior false true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 2 cover5RLRRRLRLRLLLTree (by decide +kernel)

private def cover5RLRRRLRLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-3 / 4) true))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (29 / 192) false)))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.witness (24 / 13) false)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (64 / 37) false))))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (15679283 / 100000000) false))))
          (Tree.witness (15679283 / 100000000) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (-17 / 24) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (11 / 96) false)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (15679283 / 100000000) false))))
              (Tree.split
                (Tree.split
                  (Tree.witness (-2 / 3) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (17 / 192) false)
                      (Tree.witness (25000000 / 5300587) true))))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (5 / 48) false)
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.witness (1 / 12) false)))))
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (25000000 / 5300587) true)))))
          (Tree.split
            (Tree.witness (1 / 12) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (-145 / 192) true))
              (Tree.witness (-35 / 48) true)))))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.witness (19 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-23 / 32) true)))
          (Tree.witness (5 / 64) false)))))

private theorem cover5RLRRRLRLRLLR : Exterior false true false (⟨(0), (1 / 4), (-1 / 4), (0), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 4), (-1 / 4), (0), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 2 cover5RLRRRLRLRLLRTree (by decide +kernel)


private theorem cover5RLRRRLRLRLL : Exterior false true false (⟨(0), (1 / 4), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 1 = (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 1 = (⟨(0), (1 / 4), (-1 / 4), (0), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 4), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover5RLRRRLRLRLLL) (hr.symm ▸ cover5RLRRRLRLRLLR)

private def cover5RLRRRLRLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (15679283 / 100000000) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-73 / 96) true))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (17 / 192) false)))

private theorem cover5RLRRRLRLRLR : Exterior false true false (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 1 cover5RLRRRLRLRLRTree (by decide +kernel)


private theorem cover5RLRRRLRLRL : Exterior false true false (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 0 = (⟨(0), (1 / 4), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover5RLRRRLRLRLL) (hr.symm ▸ cover5RLRRRLRLRLR)

private def cover5RLRRRLRLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (64 / 37) false)
        (Tree.split
          (Tree.split
            (Tree.witness (24 / 13) false)
            (Tree.split
              (Tree.witness (192 / 107) false)
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (96 / 53) false)))
      (Tree.witness (16 / 9) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (192 / 115) false))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (192 / 115) false)))

private theorem cover5RLRRRLRLRRLLL : Exterior false true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 2), (1), (1 / 2), (1)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 3 cover5RLRRRLRLRRLLLTree (by decide +kernel)

private def cover5RLRRRLRLRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (32 / 19) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-11 / 32) true)
                  (Tree.split
                    (Tree.witness (-67 / 192) true)
                    (Tree.split
                      (Tree.witness (96 / 55) false)
                      (Tree.split
                        (Tree.witness (-19 / 48) true)
                        (Tree.split
                          (Tree.witness (17 / 192) false)
                          (Tree.witness (-19 / 48) true))))))
                (Tree.witness (-77 / 192) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-5 / 16) true)
                  (Tree.witness (19 / 192) false))
                (Tree.witness (-23 / 64) true)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (11 / 96) false)
                (Tree.witness (-11 / 32) true))
              (Tree.witness (25 / 192) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-11 / 32) true)
                  (Tree.witness (5 / 64) false))
                (Tree.witness (-25 / 64) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-67 / 192) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 55) false)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (64 / 37) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (17 / 192) false)
                (Tree.witness (-65 / 192) true))
              (Tree.split
                (Tree.witness (5 / 64) false)
                (Tree.split
                  (Tree.witness (-1 / 3) true)
                  (Tree.witness (7 / 96) false)))))))
      (Tree.witness (-31 / 96) true))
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
            (Tree.split
              (Tree.split
                (Tree.witness (5 / 48) false)
                (Tree.witness (-65 / 192) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true)))))
        (Tree.witness (19 / 192) false))
      (Tree.witness (-29 / 96) true)))

private theorem cover5RLRRRLRLRRLLR : Exterior false true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 3 cover5RLRRRLRLRRLLRTree (by decide +kernel)


private theorem cover5RLRRRLRLRRLL : Exterior false true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 2 = (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 2 = (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 2 (hl.symm ▸ cover5RLRRRLRLRRLLL) (hr.symm ▸ cover5RLRRRLRLRRLLR)

private def cover5RLRRRLRLRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (96 / 55) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 43) true)
              (Tree.split
                (Tree.witness (48 / 11) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (48 / 11) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (19 / 192) false)
                        (Tree.split
                          (Tree.witness (192 / 115) false)
                          (Tree.witness (1 / 12) false)))
                      (Tree.witness (192 / 43) true)))
                  (Tree.witness (192 / 47) true))))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 55) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 19) false)
                    (Tree.witness (11 / 192) false))
                  (Tree.witness (96 / 55) false))
                (Tree.split
                  (Tree.witness (7 / 96) false)
                  (Tree.witness (32 / 19) false))))
            (Tree.witness (32 / 19) false)))
        (Tree.witness (64 / 37) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 59) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (7 / 64) false)
                        (Tree.split
                          (Tree.witness (192 / 47) true)
                          (Tree.witness (17 / 192) false)))
                      (Tree.witness (192 / 43) true))
                    (Tree.witness (1 / 12) false))
                  (Tree.witness (48 / 29) false))
                (Tree.split
                  (Tree.witness (17 / 192) false)
                  (Tree.witness (192 / 121) false))))
            (Tree.witness (96 / 23) true))
          (Tree.split
            (Tree.witness (19 / 192) false)
            (Tree.split
              (Tree.witness (32 / 19) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (5 / 64) false)
                  (Tree.witness (32 / 19) false))
                (Tree.witness (5 / 64) false)))))
        (Tree.witness (96 / 59) false))))

private theorem cover5RLRRRLRLRRLR : Exterior false true false (⟨(0), (1 / 4), (-1 / 4), (0), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 4), (-1 / 4), (0), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 2 cover5RLRRRLRLRRLRTree (by decide +kernel)


private theorem cover5RLRRRLRLRRL : Exterior false true false (⟨(0), (1 / 4), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 1 = (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 1 = (⟨(0), (1 / 4), (-1 / 4), (0), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 4), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 1 (hl.symm ▸ cover5RLRRRLRLRRLL) (hr.symm ▸ cover5RLRRRLRLRRLR)

private def cover5RLRRRLRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (24 / 13) false)
                (Tree.witness (25 / 192) false))
              (Tree.witness (96 / 53) false))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (64 / 35) false)))
          (Tree.witness (16 / 9) false))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (48 / 29) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (19 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 115) false)
                (Tree.witness (-67 / 192) true))
              (Tree.witness (96 / 59) false))
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 19) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (1 / 16) false)
                    (Tree.witness (-19 / 48) true))
                  (Tree.witness (-192 / 7) false)))
              (Tree.witness (64 / 39) false))))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (23 / 192) false)
                (Tree.witness (-61 / 192) true))
              (Tree.split
                (Tree.witness (11 / 96) false)
                (Tree.witness (17 / 192) false)))
            (Tree.witness (17 / 192) false)))))
    (Tree.split
      (Tree.witness (96 / 55) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (5 / 64) false)
              (Tree.witness (192 / 115) false))
            (Tree.witness (5 / 96) false))
          (Tree.witness (12 / 7) false))
        (Tree.split
          (Tree.witness (7 / 96) false)
          (Tree.witness (8 / 5) false)))))

private theorem cover5RLRRRLRLRRR : Exterior false true false (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) :=
  check_sound false true false (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 1 cover5RLRRRLRLRRRTree (by decide +kernel)


private theorem cover5RLRRRLRLRR : Exterior false true false (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 0 = (⟨(0), (1 / 4), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 0 (hl.symm ▸ cover5RLRRRLRLRRL) (hr.symm ▸ cover5RLRRRLRLRRR)


private theorem cover5RLRRRLRLR : Exterior false true false (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover5RLRRRLRLRL) (hr.symm ▸ cover5RLRRRLRLRR)


private theorem cover5RLRRRLRL : Exterior false true false (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover5RLRRRLRLL) (hr.symm ▸ cover5RLRRRLRLR)

public theorem cover5RLRRRLRL_checked : Exterior false true false (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) := cover5RLRRRLRL

end CFM.Six.PhaseCover
