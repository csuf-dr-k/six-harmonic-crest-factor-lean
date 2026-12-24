module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover0RRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-85 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-5 / 96) false)
            (Tree.split
              (Tree.witness (-31 / 64) true)
              (Tree.witness (-7 / 64) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-7 / 12) true)
                (Tree.split
                  (Tree.witness (-53 / 96) true)
                  (Tree.witness (13 / 24) false)))
              (Tree.witness (-5 / 48) false))
            (Tree.witness (-109 / 192) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-5 / 96) false)
            (Tree.witness (-85 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-29 / 64) true)
              (Tree.witness (-5 / 64) false))
            (Tree.witness (-95 / 192) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (61 / 96) false)
              (Tree.witness (-5 / 96) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-31 / 64) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (19 / 32) false)
                        (Tree.witness (-3 / 32) false))
                      (Tree.witness (-95 / 192) true))
                    (Tree.witness (-11 / 24) true)))
                (Tree.split
                  (Tree.witness (-85 / 192) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (109 / 192) false)
                      (Tree.split
                        (Tree.witness (-85 / 192) true)
                        (Tree.split
                          (Tree.witness (-89 / 192) true)
                          (Tree.witness (21 / 32) false))))
                    (Tree.split
                      (Tree.witness (13 / 24) false)
                      (Tree.witness (-95 / 192) true)))))
              (Tree.witness (-19 / 192) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (109 / 192) false)
              (Tree.split
                (Tree.witness (-7 / 64) false)
                (Tree.split
                  (Tree.witness (-7 / 64) false)
                  (Tree.witness (103 / 192) false))))
            (Tree.split
              (Tree.split
                (Tree.witness (-25 / 48) true)
                (Tree.split
                  (Tree.witness (-25 / 48) true)
                  (Tree.split
                    (Tree.witness (55 / 96) false)
                    (Tree.witness (-101 / 192) true))))
              (Tree.witness (-13 / 96) false))))))
    (Tree.witness (-3 / 32) false))

private theorem cover0RRLLL : Exterior true true true (⟨(0), (1), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true true true (⟨(0), (1), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 0 cover0RRLLLTree (by decide +kernel)

private def cover0RRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-9 / 16) true)
      (Tree.split
        (Tree.witness (-25 / 48) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-23 / 48) true)
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-113 / 192) true))))
    (Tree.split
      (Tree.witness (-17 / 32) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-15 / 32) true)
            (Tree.split
              (Tree.witness (-107 / 192) true)
              (Tree.split
                (Tree.witness (-9 / 16) true)
                (Tree.split
                  (Tree.witness (-192 / 137) true)
                  (Tree.witness (-53 / 96) true)))))
          (Tree.witness (-17 / 32) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-9 / 64) false)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-37 / 64) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-17 / 96) false)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-60607241 / 100000000) true))))))
          (Tree.witness (-17 / 32) true)))))

private theorem cover0RRLLR : Exterior true true true (⟨(0), (1), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true true true (⟨(0), (1), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 cover0RRLLRTree (by decide +kernel)


private theorem cover0RRLL : Exterior true true true (⟨(0), (1), (0), (1), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(0), (1), (0), (1), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover0RRLLL) (hr.symm ▸ cover0RRLLR)

private def cover0RRLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-7 / 12) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (32 / 9) true)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-67 / 96) true))
        (Tree.witness (-9 / 16) true)))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover0RRLRLLL : Exterior true true true (⟨(0), (1 / 2), (0), (1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true true true (⟨(0), (1 / 2), (0), (1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 cover0RRLRLLLTree (by decide +kernel)

private def cover0RRLRLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-13 / 24) true)
            (Tree.witness (4) true))
          (Tree.witness (-7 / 12) true))
        (Tree.split
          (Tree.witness (192 / 53) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (109 / 192) false)
                (Tree.split
                  (Tree.witness (-55 / 96) true)
                  (Tree.split
                    (Tree.witness (48 / 13) true)
                    (Tree.witness (-9 / 16) true))))
              (Tree.witness (-35 / 64) true))
            (Tree.witness (192 / 53) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-107 / 192) true)
                (Tree.witness (-1 / 12) false))
              (Tree.witness (-107 / 192) true))
            (Tree.split
              (Tree.witness (-29 / 48) true)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-115 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 49) true)
                    (Tree.witness (-13 / 24) true))
                  (Tree.witness (-64 / 5) false))
                (Tree.witness (-96 / 7) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-35 / 64) true)
                  (Tree.split
                    (Tree.witness (32 / 9) true)
                    (Tree.witness (-103 / 192) true)))
                (Tree.witness (-1 / 12) false)))
            (Tree.witness (32 / 9) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-37 / 64) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1 / 16) false)
                      (Tree.witness (-64 / 5) false))
                    (Tree.witness (-109 / 192) true)))
                (Tree.split
                  (Tree.witness (-13 / 24) true)
                  (Tree.split
                    (Tree.witness (-64 / 5) false)
                    (Tree.witness (-5 / 64) false))))
              (Tree.witness (-13 / 24) true))
            (Tree.split
              (Tree.witness (-192 / 7) false)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-24) false))))))))
    (Tree.split
      (Tree.witness (-33 / 64) true)
      (Tree.split
        (Tree.witness (-7 / 12) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-35 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.witness (24 / 7) true)
                (Tree.split
                  (Tree.witness (-9 / 16) true)
                  (Tree.witness (192 / 59) true)))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-37 / 64) true)))))

private theorem cover0RRLRLLRLL : Exterior true true true (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) :=
  check_sound true true true (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) 4 cover0RRLRLLRLLTree (by decide +kernel)

private def cover0RRLRLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (32 / 9) true)
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 55) true)
          (Tree.witness (-71 / 96) true))
        (Tree.witness (-48) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 59) true)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (64 / 21) true)))
        (Tree.witness (192 / 61) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (16 / 5) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (192 / 65) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.split
          (Tree.witness (64 / 21) true)
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 21) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (192 / 65) true))))))

private theorem cover0RRLRLLRLR : Exterior true true true (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) :=
  check_sound true true true (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) 4 cover0RRLRLLRLRTree (by decide +kernel)


private theorem cover0RRLRLLRL : Exterior true true true (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover0RRLRLLRLL) (hr.symm ▸ cover0RRLRLLRLR)

private def cover0RRLRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-9 / 16) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (25 / 48) false)))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-7 / 12) true)
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.witness (-19 / 32) true))
    (Tree.split
      (Tree.witness (-131 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (192 / 67) true))
            (Tree.witness (-23 / 32) true)))
        (Tree.witness (-17 / 24) true))))

private theorem cover0RRLRLLRR : Exterior true true true (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true true true (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 cover0RRLRLLRRTree (by decide +kernel)


private theorem cover0RRLRLLR : Exterior true true true (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover0RRLRLLRL) (hr.symm ▸ cover0RRLRLLRR)


private theorem cover0RRLRLL : Exterior true true true (⟨(0), (1 / 2), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(0), (1 / 2), (0), (1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(0), (1 / 2), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover0RRLRLLL) (hr.symm ▸ cover0RRLRLLR)

private def cover0RRLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-5 / 64) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-133 / 192) true)
          (Tree.split
            (Tree.witness (-5 / 96) false)
            (Tree.split
              (Tree.witness (-48) false)
              (Tree.witness (-37 / 48) true))))
        (Tree.split
          (Tree.witness (-125 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 45) false)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-3 / 32) false)))))
    (Tree.split
      (Tree.witness (-115 / 192) true)
      (Tree.witness (-67 / 96) true)))

private theorem cover0RRLRLRL : Exterior true true true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true true true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 cover0RRLRLRLTree (by decide +kernel)

private def cover0RRLRLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-5 / 48) false)
            (Tree.split
              (Tree.witness (-96 / 7) false)
              (Tree.witness (-5 / 64) false)))
          (Tree.split
            (Tree.witness (-23 / 192) false)
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-5 / 64) false)
            (Tree.witness (-96 / 7) false))
          (Tree.split
            (Tree.witness (-5 / 48) false)
            (Tree.witness (-192 / 7) false))))
      (Tree.split
        (Tree.witness (-17 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-11 / 96) false)
            (Tree.witness (-96 / 7) false))
          (Tree.split
            (Tree.witness (-13 / 96) false)
            (Tree.witness (-64 / 3) false)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-23 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-9 / 64) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-7 / 64) false)
                  (Tree.witness (-32) false))
                (Tree.witness (-23 / 192) false))
              (Tree.witness (-55 / 96) true)))
          (Tree.witness (-1 / 8) false)))
      (Tree.witness (-13 / 96) false)))

private theorem cover0RRLRLRRLL : Exterior true true true (⟨(1 / 2), (1), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) :=
  check_sound true true true (⟨(1 / 2), (1), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) 4 cover0RRLRLRRLLTree (by decide +kernel)

private def cover0RRLRLRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-64) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-64) false))
                (Tree.split
                  (Tree.witness (-5 / 48) false)
                  (Tree.witness (-192 / 5) false)))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (48 / 35) false))
          (Tree.witness (-65 / 96) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-24) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-115 / 192) true)
                  (Tree.witness (192 / 65) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 139) false)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.split
                    (Tree.witness (192) false)
                    (Tree.split
                      (Tree.witness (-7 / 12) true)
                      (Tree.witness (-96) false))))))
            (Tree.witness (192 / 67) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-192) false)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.split
              (Tree.witness (-48) false)
              (Tree.split
                (Tree.witness (192 / 71) true)
                (Tree.witness (32) false))))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-11 / 96) false)
            (Tree.witness (24 / 17) false))
          (Tree.split
            (Tree.witness (-9 / 64) false)
            (Tree.split
              (Tree.witness (192) false)
              (Tree.witness (-29 / 192) false))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 3) false)
              (Tree.witness (-1 / 8) false))
            (Tree.witness (-192) false))
          (Tree.split
            (Tree.witness (-11 / 96) false)
            (Tree.witness (64) false))))))

private theorem cover0RRLRLRRLR : Exterior true true true (⟨(1 / 2), (1), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) :=
  check_sound true true true (⟨(1 / 2), (1), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) 4 cover0RRLRLRRLRTree (by decide +kernel)


private theorem cover0RRLRLRRL : Exterior true true true (⟨(1 / 2), (1), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(1 / 2), (1), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(1 / 2), (1), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(1 / 2), (1), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover0RRLRLRRLL) (hr.symm ▸ cover0RRLRLRRLR)

private def cover0RRLRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1 / 8) false)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-85 / 96) true)
                (Tree.witness (-31 / 192) false))
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (-13 / 96) false)
            (Tree.witness (-21 / 32) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-29 / 192) false)
              (Tree.split
                (Tree.witness (-169 / 192) true)
                (Tree.witness (-29 / 192) false)))
            (Tree.split
              (Tree.witness (-1 / 6) false)
              (Tree.witness (-181 / 192) true)))))
      (Tree.witness (-5 / 32) false))
    (Tree.split
      (Tree.witness (-43 / 48) true)
      (Tree.split
        (Tree.witness (-17 / 24) true)
        (Tree.split
          (Tree.witness (-35 / 48) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-21 / 32) true)
              (Tree.split
                (Tree.witness (-85 / 96) true)
                (Tree.witness (-3 / 4) true)))
            (Tree.witness (-19 / 24) true))))))

private theorem cover0RRLRLRRR : Exterior true true true (⟨(1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true true true (⟨(1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 cover0RRLRLRRRTree (by decide +kernel)


private theorem cover0RRLRLRR : Exterior true true true (⟨(1 / 2), (1), (1 / 2), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (1 / 2), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(1 / 2), (1), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (1 / 2), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(1 / 2), (1), (1 / 2), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover0RRLRLRRL) (hr.symm ▸ cover0RRLRLRRR)


private theorem cover0RRLRLR : Exterior true true true (⟨(1 / 2), (1), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(1 / 2), (1), (0), (1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(1 / 2), (1), (1 / 2), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(1 / 2), (1), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover0RRLRLRL) (hr.symm ▸ cover0RRLRLRR)


private theorem cover0RRLRL : Exterior true true true (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(0), (1 / 2), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(1 / 2), (1), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover0RRLRLL) (hr.symm ▸ cover0RRLRLR)

private def cover0RRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (-60607241 / 100000000) true)
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-19 / 32) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-115 / 192) true)
                    (Tree.witness (192 / 151) false))
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover0RRLRR : Exterior true true true (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true true true (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 cover0RRLRRTree (by decide +kernel)


private theorem cover0RRLR : Exterior true true true (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover0RRLRL) (hr.symm ▸ cover0RRLRR)


private theorem cover0RRL : Exterior true true true (⟨(0), (1), (0), (1), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) 3 = (⟨(0), (1), (0), (1), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) 3 = (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (-1), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(0), (1), (0), (1), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) 3 (hl.symm ▸ cover0RRLL) (hr.symm ▸ cover0RRLR)

public theorem cover0RRL_checked : Exterior true true true (⟨(0), (1), (0), (1), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) := cover0RRL
private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (24 / 5) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-60607241 / 100000000) true))
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.witness (15679283 / 100000000) false)))))
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.witness (24 / 5) true)
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (24 / 5) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.witness (25000000 / 5300587) true))))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 2 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLRTree (by decide +kernel)

public theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLR_checked : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) := cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLR
private def cover5LLRRRRRRLLRLLLTree : Tree :=
  (Tree.witness (-23 / 48) true)

private theorem cover5LLRRRRRRLLRLLL : Exterior false true false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (0), (1 / 4), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (0), (1 / 4), (0), (1 / 2)⟩ : Box) 4 cover5LLRRRRRRLLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRLLRLLRLLLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-115 / 192) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1 / 2) true)
            (Tree.split
              (Tree.witness (-32 / 13) true)
              (Tree.witness (-67 / 192) true)))
          (Tree.witness (-101 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-13 / 24) true)
            (Tree.split
              (Tree.witness (-113 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (16 / 3) true)
                    (Tree.witness (-35 / 64) true))
                  (Tree.witness (-1 / 2) true))
                (Tree.witness (-13 / 24) true))))
          (Tree.witness (-7 / 12) true)))
      (Tree.witness (-49 / 96) true)))

private theorem cover5LLRRRRRRLLRLLRLLLLL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8), (0), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8), (0), (1 / 4)⟩ : Box) 4 cover5LLRRRRRRLLRLLRLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRLLRLLRLLLLRLTree : Tree :=
  (Tree.witness (-7 / 12) true)

private theorem cover5LLRRRRRRLLRLLRLLLLRL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) 0 cover5LLRRRRRRLLRLLRLLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRLLRLLRLLLLRRLLTree : Tree :=
  (Tree.witness (-48 / 19) true)

private theorem cover5LLRRRRRRLLRLLRLLLLRRLL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (1 / 2), (5 / 8), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (1 / 2), (5 / 8), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 2 cover5LLRRRRRRLLRLLRLLLLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRLLRLLRLLLLRRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-192 / 157) false)
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 25) true)
              (Tree.witness (-65 / 192) true))
            (Tree.witness (-64 / 25) true))
          (Tree.witness (-50000000 / 18699419) true))
        (Tree.split
          (Tree.witness (16 / 3) true)
          (Tree.split
            (Tree.witness (-9 / 16) true)
            (Tree.witness (-96 / 77) false))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-37 / 64) true)
              (Tree.witness (-67 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 25) true)
                (Tree.witness (-19 / 32) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (96 / 19) true))
                (Tree.split
                  (Tree.witness (-31 / 96) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-7 / 12) true))))))
          (Tree.split
            (Tree.witness (-37 / 64) true)
            (Tree.witness (-50000000 / 18699419) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-9 / 16) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (-115 / 192) true)))))

private theorem cover5LLRRRRRRLLRLLRLLLLRRLRLL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (3 / 8), (7 / 16), (1 / 8), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (3 / 8), (7 / 16), (1 / 8), (1 / 4)⟩ : Box) 4 cover5LLRRRRRRLLRLLRLLLLRRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRLLRLLRLLLLRRLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-96 / 77) false)
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 155) false)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (25000000 / 5300587) true)))))
          (Tree.witness (-50000000 / 38852541) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 37) true)
              (Tree.split
                (Tree.witness (-96 / 37) true)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (96 / 19) true)
                      (Tree.split
                        (Tree.witness (-96 / 37) true)
                        (Tree.witness (25000000 / 5300587) true)))
                    (Tree.witness (-50000000 / 18699419) true)))))
            (Tree.witness (-96 / 37) true))
          (Tree.witness (-50000000 / 18699419) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-115 / 192) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-19 / 32) true))
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 51) false)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-50000000 / 18699419) true))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (64 / 13) true)
                          (Tree.witness (-115 / 192) true))
                        (Tree.witness (25000000 / 5300587) true)))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.split
                          (Tree.witness (25000000 / 5300587) true)
                          (Tree.witness (-115 / 192) true)))
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.split
                          (Tree.witness (-50000000 / 18699419) true)
                          (Tree.witness (-113 / 192) true)))))
                  (Tree.witness (64 / 13) true)))))
          (Tree.split
            (Tree.witness (-113 / 192) true)
            (Tree.witness (-192 / 151) false))))))

private theorem cover5LLRRRRRRLLRLLRLLLLRRLRLR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (7 / 16), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (7 / 16), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 4 cover5LLRRRRRRLLRLLRLLLLRRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRLLRLLRLLLLRRLRL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 3 = (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (3 / 8), (7 / 16), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 3 = (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (7 / 16), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRLLRLLRLLLLRRLRLL) (hr.symm ▸ cover5LLRRRRRRLLRLLRLLLLRRLRLR)

private def cover5LLRRRRRRLLRLLRLLLLRRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (-35 / 64) true)
    (Tree.witness (-50000000 / 38852541) false))

private theorem cover5LLRRRRRRLLRLLRLLLLRRLRR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (9 / 16), (5 / 8), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (9 / 16), (5 / 8), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 3 cover5LLRRRRRRLLRLLRLLLLRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRLLRLLRLLLLRRLR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 2 = (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 2 = (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (9 / 16), (5 / 8), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRLLRLLRLLLLRRLRL) (hr.symm ▸ cover5LLRRRRRRLLRLLRLLLLRRLRR)


private theorem cover5LLRRRRRRLLRLLRLLLLRRL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 1 = (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (1 / 2), (5 / 8), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 1 = (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRLLRLLRLLLLRRLL) (hr.symm ▸ cover5LLRRRRRRLLRLLRLLLLRRLR)

private def cover5LLRRRRRRLLRLLRLLLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-19 / 32) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-113 / 192) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-64 / 25) true))
              (Tree.witness (-50000000 / 18699419) true)))
          (Tree.split
            (Tree.witness (-192 / 77) true)
            (Tree.witness (-9 / 16) true))))
      (Tree.split
        (Tree.witness (-192 / 77) true)
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (-64 / 25) true)
                    (Tree.witness (-109 / 192) true)))
                (Tree.witness (-96 / 37) true))
              (Tree.witness (-50000000 / 18699419) true))))))
    (Tree.witness (-50000000 / 18699419) true))

private theorem cover5LLRRRRRRLLRLLRLLLLRRRL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (1 / 2), (5 / 8), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (1 / 2), (5 / 8), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 2 cover5LLRRRRRRLLRLLRLLLLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRLLRLLRLLLLRRRRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-60607241 / 100000000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-55 / 96) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-31 / 96) true)
                  (Tree.witness (-7 / 12) true))
                (Tree.witness (-113 / 192) true))))
          (Tree.witness (-29 / 48) true))
        (Tree.witness (-115 / 192) true))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRLLRLLRLLLLRRRRLL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (3 / 8), (7 / 16), (1 / 8), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (3 / 8), (7 / 16), (1 / 8), (1 / 4)⟩ : Box) 4 cover5LLRRRRRRLLRLLRLLLLRRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRLLRLLRLLLLRRRRLRLTree : Tree :=
  (Tree.witness (-60607241 / 100000000) true)

private theorem cover5LLRRRRRRLLRLLRLLLLRRRRLRL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) 0 cover5LLRRRRRRLLRLLRLLLLRRRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRLLRLLRLLLLRRRRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 37) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-9 / 16) true)
                  (Tree.split
                    (Tree.witness (-115 / 192) true)
                    (Tree.witness (-59 / 192) true)))
                (Tree.witness (-19 / 32) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-37 / 64) true)
                  (Tree.split
                    (Tree.witness (-29 / 48) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.witness (-19 / 32) true))))
        (Tree.split
          (Tree.witness (-115 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-19 / 32) true)
                    (Tree.witness (-55 / 192) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-96 / 37) true)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-50000000 / 18699419) true)
                        (Tree.split
                          (Tree.witness (-9 / 32) true)
                          (Tree.witness (-50000000 / 18699419) true)))
                      (Tree.split
                        (Tree.witness (-50000000 / 18699419) true)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-9 / 32) true)
                            (Tree.split
                              (Tree.witness (-115 / 192) true)
                              (Tree.witness (-1638027 / 6250000) true)))
                          (Tree.witness (-19 / 32) true))))))
                (Tree.witness (-50000000 / 18699419) true)))
            (Tree.split
              (Tree.witness (-96 / 37) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-113 / 192) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-9 / 32) true)
                        (Tree.witness (-19 / 32) true))
                      (Tree.witness (-115 / 192) true))))
                (Tree.witness (-60607241 / 100000000) true))))))
      (Tree.witness (-96 / 37) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-19 / 32) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.split
                      (Tree.witness (64 / 13) true)
                      (Tree.witness (-113 / 192) true))))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRLLRLLRLLLLRRRRLRRL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 1 cover5LLRRRRRRLLRLLRLLLLRRRRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRLLRLLRLLLLRRRRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-115 / 192) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-19 / 32) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-55 / 192) true)))
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRLLRLLRLLLLRRRRLRRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 1 cover5LLRRRRRRLLRLLRLLLLRRRRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRLLRLLRLLLLRRRRLRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 0 = (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 0 = (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRLLRLLRLLLLRRRRLRRL) (hr.symm ▸ cover5LLRRRRRRLLRLLRLLLLRRRRLRRR)


private theorem cover5LLRRRRRRLLRLLRLLLLRRRRLR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (7 / 16), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (7 / 16), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (7 / 16), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (7 / 16), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRLLRLLRLLLLRRRRLRL) (hr.symm ▸ cover5LLRRRRRRLLRLLRLLLLRRRRLRR)


private theorem cover5LLRRRRRRLLRLLRLLLLRRRRL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 3 = (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (3 / 8), (7 / 16), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 3 = (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (7 / 16), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRLLRLLRLLLLRRRRLL) (hr.symm ▸ cover5LLRRRRRRLLRLLRLLLLRRRRLR)

private def cover5LLRRRRRRLLRLLRLLLLRRRRRTree : Tree :=
  (Tree.witness (-60607241 / 100000000) true)

private theorem cover5LLRRRRRRLLRLLRLLLLRRRRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (9 / 16), (5 / 8), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (9 / 16), (5 / 8), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 3 cover5LLRRRRRRLLRLLRLLLLRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRLLRLLRLLLLRRRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 2 = (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 2 = (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (9 / 16), (5 / 8), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRLLRLLRLLLLRRRRL) (hr.symm ▸ cover5LLRRRRRRLLRLLRLLLLRRRRR)


private theorem cover5LLRRRRRRLLRLLRLLLLRRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 1 = (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (1 / 2), (5 / 8), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 1 = (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRLLRLLRLLLLRRRL) (hr.symm ▸ cover5LLRRRRRRLLRLLRLLLLRRRR)


private theorem cover5LLRRRRRRLLRLLRLLLLRR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 0 = (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 0 = (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRLLRLLRLLLLRRL) (hr.symm ▸ cover5LLRRRRRRLLRLLRLLLLRRR)


private theorem cover5LLRRRRRRLLRLLRLLLLR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2), (0), (1 / 4)⟩ : Box) 4 = (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2), (0), (1 / 4)⟩ : Box) 4 = (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2), (0), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRLLRLLRLLLLRL) (hr.symm ▸ cover5LLRRRRRRLLRLLRLLLLRR)


private theorem cover5LLRRRRRRLLRLLRLLLL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 3 = (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 3 = (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2), (0), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRLLRLLRLLLLL) (hr.symm ▸ cover5LLRRRRRRLLRLLRLLLLR)

private def cover5LLRRRRRRLLRLLRLLLRTree : Tree :=
  (Tree.split
    (Tree.witness (-113 / 192) true)
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5LLRRRRRRLLRLLRLLLR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (5 / 8), (3 / 4), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (5 / 8), (3 / 4), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 3 cover5LLRRRRRRLLRLLRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRLLRLLRLLL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 2 = (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 2 = (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (5 / 8), (3 / 4), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRLLRLLRLLLL) (hr.symm ▸ cover5LLRRRRRRLLRLLRLLLR)

private def cover5LLRRRRRRLLRLLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-109 / 192) true)
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (192 / 37) true))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.witness (-50000000 / 38852541) false))
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (64 / 13) true)
                        (Tree.witness (-60607241 / 100000000) true))
                      (Tree.witness (25000000 / 5300587) true)))))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-115 / 192) true))
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRLLRLLRLLR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 2 cover5LLRRRRRRLLRLLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRLLRLLRLL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 1 = (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 1 = (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRLLRLLRLLL) (hr.symm ▸ cover5LLRRRRRRLLRLLRLLR)

private def cover5LLRRRRRRLLRLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-113 / 192) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-55 / 96) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-50000000 / 18699419) true)
                        (Tree.witness (-113 / 192) true))
                      (Tree.witness (-19 / 32) true))))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRLLRLLRLR : Exterior false true false (⟨(-1 / 8), (0), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (0), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 1 cover5LLRRRRRRLLRLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRLLRLLRL : Exterior false true false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 0 = (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 0 = (⟨(-1 / 8), (0), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRLLRLLRLL) (hr.symm ▸ cover5LLRRRRRRLLRLLRLR)

private def cover5LLRRRRRRLLRLLRRLLLLTree : Tree :=
  (Tree.witness (-27 / 64) true)

private theorem cover5LLRRRRRRLLRLLRRLLLL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8), (1 / 4), (1 / 2)⟩ : Box) 4 cover5LLRRRRRRLLRLLRRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRLLRLLRRLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.witness (-50000000 / 18699419) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-21 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-7 / 24) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.witness (25000000 / 5300587) true)))))
            (Tree.split
              (Tree.witness (-7 / 24) true)
              (Tree.split
                (Tree.witness (24 / 5) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-50000000 / 18699419) true)
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.split
                        (Tree.witness (-61 / 192) true)
                        (Tree.witness (25000000 / 5300587) true)))
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-50000000 / 18699419) true)
                        (Tree.split
                          (Tree.witness (25000000 / 5300587) true)
                          (Tree.witness (-50000000 / 18699419) true)))
                      (Tree.split
                        (Tree.witness (-50000000 / 18699419) true)
                        (Tree.split
                          (Tree.witness (25000000 / 5300587) true)
                          (Tree.witness (-19 / 32) true))))
                    (Tree.witness (-21 / 64) true))))))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (-21 / 64) true)
                (Tree.witness (-50000000 / 18699419) true)))
            (Tree.witness (-23 / 48) true))
          (Tree.witness (-7 / 16) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-7 / 12) true)
                    (Tree.witness (-71 / 192) true))
                  (Tree.witness (-50000000 / 18699419) true))
                (Tree.witness (-50000000 / 18699419) true))))
          (Tree.witness (-23 / 64) true)))))

private theorem cover5LLRRRRRRLLRLLRRLLLRLL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8)⟩ : Box) 1 cover5LLRRRRRRLLRLLRRLLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRLLRLLRRLLLRLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-31 / 96) true)
    (Tree.split
      (Tree.witness (-89 / 192) true)
      (Tree.witness (-50000000 / 18699419) true)))

private theorem cover5LLRRRRRRLLRLLRRLLLRLRL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (1 / 2), (5 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (1 / 2), (5 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8)⟩ : Box) 2 cover5LLRRRRRRLLRLLRRLLLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRLLRLLRRLLLRLRRLLTree : Tree :=
  (Tree.witness (-67 / 192) true)

private theorem cover5LLRRRRRRLLRLLRRLLLRLRRLL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (3 / 8), (7 / 16), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (3 / 8), (7 / 16), (1 / 4), (3 / 8)⟩ : Box) 4 cover5LLRRRRRRLLRLLRRLLLRLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRLLRLLRRLLLRLRRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-59 / 192) true)
      (Tree.split
        (Tree.witness (-65 / 192) true)
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-31 / 96) true)
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-29 / 96) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-19 / 64) true)
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.split
                        (Tree.witness (-19 / 64) true)
                        (Tree.witness (25000000 / 5300587) true)))
                    (Tree.witness (25000000 / 5300587) true))))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.split
                        (Tree.witness (-29 / 96) true)
                        (Tree.witness (25000000 / 5300587) true)))
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.split
                  (Tree.witness (-19 / 64) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-7 / 12) true)
          (Tree.witness (-71 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1 / 3) true))
                  (Tree.split
                    (Tree.witness (-29 / 48) true)
                    (Tree.witness (-31 / 96) true)))
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.witness (-19 / 32) true))
            (Tree.witness (-115 / 192) true))
          (Tree.witness (-1 / 3) true)))))

private theorem cover5LLRRRRRRLLRLLRRLLLRLRRLRLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (7 / 16), (1 / 2), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (7 / 16), (1 / 2), (1 / 4), (5 / 16)⟩ : Box) 1 cover5LLRRRRRRLLRLLRRLLLRLRRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRLLRLLRRLLLRLRRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-65 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-29 / 96) true)
            (Tree.split
              (Tree.witness (-61 / 192) true)
              (Tree.split
                (Tree.witness (-29 / 96) true)
                (Tree.witness (-29 / 48) true))))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.witness (-11 / 32) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (-29 / 48) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-7 / 12) true)
          (Tree.witness (-35 / 96) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-29 / 96) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-115 / 192) true))
              (Tree.witness (-19 / 32) true))
            (Tree.witness (-115 / 192) true))
          (Tree.witness (-1 / 3) true)))
      (Tree.split
        (Tree.witness (-37 / 64) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (-65 / 192) true)))))

private theorem cover5LLRRRRRRLLRLLRRLLLRLRRLRLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (7 / 16), (1 / 2), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (7 / 16), (1 / 2), (1 / 4), (5 / 16)⟩ : Box) 1 cover5LLRRRRRRLLRLLRRLLLRLRRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRLLRLLRRLLLRLRRLRL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (7 / 16), (1 / 2), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (7 / 16), (1 / 2), (1 / 4), (5 / 16)⟩ : Box) 0 = (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (7 / 16), (1 / 2), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (7 / 16), (1 / 2), (1 / 4), (5 / 16)⟩ : Box) 0 = (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (7 / 16), (1 / 2), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (7 / 16), (1 / 2), (1 / 4), (5 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRLLRLLRRLLLRLRRLRLL) (hr.symm ▸ cover5LLRRRRRRLLRLLRRLLLRLRRLRLR)

private def cover5LLRRRRRRLLRLLRRLLLRLRRLRRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRLLRLLRRLLLRLRRLRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (7 / 16), (1 / 2), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (7 / 16), (1 / 2), (5 / 16), (3 / 8)⟩ : Box) 0 cover5LLRRRRRRLLRLLRRLLLRLRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRLLRLLRRLLLRLRRLR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (7 / 16), (1 / 2), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (7 / 16), (1 / 2), (1 / 4), (3 / 8)⟩ : Box) 4 = (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (7 / 16), (1 / 2), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (7 / 16), (1 / 2), (1 / 4), (3 / 8)⟩ : Box) 4 = (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (7 / 16), (1 / 2), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (7 / 16), (1 / 2), (1 / 4), (3 / 8)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRLLRLLRRLLLRLRRLRL) (hr.symm ▸ cover5LLRRRRRRLLRLLRRLLLRLRRLRR)


private theorem cover5LLRRRRRRLLRLLRRLLLRLRRL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (3 / 8), (1 / 2), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (3 / 8), (1 / 2), (1 / 4), (3 / 8)⟩ : Box) 3 = (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (3 / 8), (7 / 16), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (3 / 8), (1 / 2), (1 / 4), (3 / 8)⟩ : Box) 3 = (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (7 / 16), (1 / 2), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (3 / 8), (1 / 2), (1 / 4), (3 / 8)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRLLRLLRRLLLRLRRLL) (hr.symm ▸ cover5LLRRRRRRLLRLLRRLLLRLRRLR)

private def cover5LLRRRRRRLLRLLRRLLLRLRRRTree : Tree :=
  (Tree.split
    (Tree.witness (-97 / 192) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-7 / 12) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1 / 3) true)))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-113 / 192) true)
              (Tree.witness (-50000000 / 18699419) true))
            (Tree.witness (-50000000 / 18699419) true))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.witness (-37 / 96) true)))

private theorem cover5LLRRRRRRLLRLLRRLLLRLRRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (9 / 16), (5 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (9 / 16), (5 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8)⟩ : Box) 3 cover5LLRRRRRRLLRLLRRLLLRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRLLRLLRRLLLRLRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8)⟩ : Box) 2 = (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (3 / 8), (1 / 2), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8)⟩ : Box) 2 = (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (9 / 16), (5 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRLLRLLRRLLLRLRRL) (hr.symm ▸ cover5LLRRRRRRLLRLLRRLLLRLRRR)


private theorem cover5LLRRRRRRLLRLLRRLLLRLR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8)⟩ : Box) 1 = (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (1 / 2), (5 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8)⟩ : Box) 1 = (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRLLRLLRRLLLRLRL) (hr.symm ▸ cover5LLRRRRRRLLRLLRRLLLRLRR)


private theorem cover5LLRRRRRRLLRLLRRLLLRL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8)⟩ : Box) 0 = (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8)⟩ : Box) 0 = (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRLLRLLRRLLLRLL) (hr.symm ▸ cover5LLRRRRRRLLRLLRRLLLRLR)

private def cover5LLRRRRRRLLRLLRRLLLRRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRLLRLLRRLLLRR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2)⟩ : Box) 0 cover5LLRRRRRRLLRLLRRLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRLLRLLRRLLLR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRLLRLLRRLLLRL) (hr.symm ▸ cover5LLRRRRRRLLRLLRRLLLRR)


private theorem cover5LLRRRRRRLLRLLRRLLL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRLLRLLRRLLLL) (hr.symm ▸ cover5LLRRRRRRLLRLLRRLLLR)

private def cover5LLRRRRRRLLRLLRRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (-97 / 192) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-97 / 192) true)
              (Tree.witness (-50000000 / 18699419) true))
            (Tree.witness (-50000000 / 18699419) true)))
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.witness (-49 / 96) true)))
      (Tree.witness (-41 / 96) true)))

private theorem cover5LLRRRRRRLLRLLRRLLR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (5 / 8), (3 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (5 / 8), (3 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) 3 cover5LLRRRRRRLLRLLRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRLLRLLRRLL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (5 / 8), (3 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRLLRLLRRLLL) (hr.symm ▸ cover5LLRRRRRRLLRLLRRLLR)

private def cover5LLRRRRRRLLRLLRRLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-15 / 32) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-7 / 12) true))
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (-7 / 12) true))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.witness (-50000000 / 38852541) false))
                      (Tree.witness (-50000000 / 38852541) false))
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-9 / 16) true)
                        (Tree.split
                          (Tree.witness (-50000000 / 38852541) false)
                          (Tree.split
                            (Tree.witness (25000000 / 5300587) true)
                            (Tree.witness (-55 / 96) true))))
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-115 / 192) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-11 / 32) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.witness (-17 / 48) true)
                    (Tree.witness (25000000 / 5300587) true))))))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-7 / 12) true))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.split
                          (Tree.witness (-60607241 / 100000000) true)
                          (Tree.witness (25000000 / 5300587) true))))
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.split
                          (Tree.witness (-60607241 / 100000000) true)
                          (Tree.witness (25000000 / 5300587) true)))
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.split
              (Tree.witness (-53 / 96) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-71 / 192) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (-25 / 48) true)))))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-7 / 12) true))))
      (Tree.witness (-67 / 192) true)))

private theorem cover5LLRRRRRRLLRLLRRLRL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) 3 cover5LLRRRRRRLLRLLRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRLLRLLRRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (-103 / 192) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-53 / 96) true)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-50000000 / 38852541) false)))
                  (Tree.witness (-13 / 24) true))))
            (Tree.witness (-113 / 192) true))
          (Tree.witness (-55 / 96) true))
        (Tree.witness (-115 / 192) true))
      (Tree.witness (-43 / 96) true)))

private theorem cover5LLRRRRRRLLRLLRRLRR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) 3 cover5LLRRRRRRLLRLLRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRLLRLLRRLR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRLLRLLRRLRL) (hr.symm ▸ cover5LLRRRRRRLLRLLRRLRR)


private theorem cover5LLRRRRRRLLRLLRRL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRLLRLLRRLL) (hr.symm ▸ cover5LLRRRRRRLLRLLRRLR)

private def cover5LLRRRRRRLLRLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-95 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 32) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-61 / 192) true)
                    (Tree.split
                      (Tree.witness (-1 / 3) true)
                      (Tree.split
                        (Tree.witness (-29 / 96) true)
                        (Tree.split
                          (Tree.witness (-113 / 192) true)
                          (Tree.split
                            (Tree.witness (-60607241 / 100000000) true)
                            (Tree.witness (-3 / 8) true))))))
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.split
                (Tree.witness (-33 / 64) true)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (-5 / 12) true))))
            (Tree.split
              (Tree.split
                (Tree.witness (-47 / 96) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-1 / 3) true)
                          (Tree.split
                            (Tree.split
                              (Tree.split
                                (Tree.witness (-5 / 16) true)
                                (Tree.witness (-29 / 48) true))
                              (Tree.witness (-60607241 / 100000000) true))
                            (Tree.witness (-1638027 / 6250000) true)))
                        (Tree.split
                          (Tree.witness (-113 / 192) true)
                          (Tree.split
                            (Tree.witness (-60607241 / 100000000) true)
                            (Tree.witness (-23 / 64) true))))
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-55 / 96) true)
                          (Tree.split
                            (Tree.witness (-60607241 / 100000000) true)
                            (Tree.witness (-1 / 3) true)))
                        (Tree.witness (-60607241 / 100000000) true)))
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-37 / 64) true)
                          (Tree.split
                            (Tree.witness (-60607241 / 100000000) true)
                            (Tree.witness (-67 / 192) true)))
                        (Tree.witness (-60607241 / 100000000) true))
                      (Tree.witness (-60607241 / 100000000) true)))
                  (Tree.witness (-3 / 8) true)))
              (Tree.witness (-31 / 64) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-95 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-61 / 192) true)
                        (Tree.witness (-50000000 / 18699419) true))
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-37 / 64) true)
                          (Tree.witness (13 / 96) false))
                        (Tree.witness (-60607241 / 100000000) true)))
                    (Tree.witness (13 / 96) false))
                  (Tree.witness (-19 / 48) true)))
              (Tree.witness (-95 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-35 / 64) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-3 / 8) true)))
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.witness (-27 / 64) true)))
    (Tree.witness (-1 / 2) true))

private theorem cover5LLRRRRRRLLRLLRRRL : Exterior false true false (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) 2 cover5LLRRRRRRLLRLLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRLLRLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-17 / 32) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-103 / 192) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (-21 / 64) true)
                    (Tree.split
                      (Tree.witness (-35 / 96) true)
                      (Tree.witness (-113 / 192) true)))))
              (Tree.witness (-29 / 48) true))
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-19 / 32) true))
        (Tree.witness (-19 / 48) true)))
    (Tree.witness (-9 / 16) true))

private theorem cover5LLRRRRRRLLRLLRRRR : Exterior false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) 2 cover5LLRRRRRRLLRLLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRLLRLLRRR : Exterior false true false (⟨(-1 / 8), (0), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (0), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRLLRLLRRRL) (hr.symm ▸ cover5LLRRRRRRLLRLLRRRR)


private theorem cover5LLRRRRRRLLRLLRR : Exterior false true false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 8), (0), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRLLRLLRRL) (hr.symm ▸ cover5LLRRRRRRLLRLLRRR)


private theorem cover5LLRRRRRRLLRLLR : Exterior false true false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRLLRLLRL) (hr.symm ▸ cover5LLRRRRRRLLRLLRR)


private theorem cover5LLRRRRRRLLRLL : Exterior false true false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (0), (1 / 4), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRLLRLLL) (hr.symm ▸ cover5LLRRRRRRLLRLLR)

private def cover5LLRRRRRRLLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-35 / 64) true)
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.witness (-31 / 64) true)))

private theorem cover5LLRRRRRRLLRLR : Exterior false true false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (3 / 4), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (3 / 4), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 cover5LLRRRRRRLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRLLRL : Exterior false true false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (3 / 4), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRLLRLL) (hr.symm ▸ cover5LLRRRRRRLLRLR)

private def cover5LLRRRRRRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-17 / 32) true)
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-49 / 96) true))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (25000000 / 5300587) true)))))
    (Tree.witness (-37 / 64) true))

private theorem cover5LLRRRRRRLLRR : Exterior false true false (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 cover5LLRRRRRRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRLLR : Exterior false true false (⟨(-1 / 4), (0), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (0), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRLLRL) (hr.symm ▸ cover5LLRRRRRRLLRR)

public theorem cover5LLRRRRRRLLR_checked : Exterior false true false (⟨(-1 / 4), (0), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := cover5LLRRRRRRLLR
private def cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (9 / 64) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-13 / 48) true)
                    (Tree.witness (13 / 96) false))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-13 / 48) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (9 / 64) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (9 / 64) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 145) false)
                      (Tree.witness (-41 / 64) true))
                    (Tree.witness (-41 / 64) true))
                  (Tree.split
                    (Tree.witness (-53 / 192) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.witness (-53 / 192) true)
                        (Tree.split
                          (Tree.witness (-61 / 96) true)
                          (Tree.split
                            (Tree.witness (-31 / 48) true)
                            (Tree.witness (-1638027 / 6250000) true)))))))
                (Tree.split
                  (Tree.witness (9 / 64) false)
                  (Tree.witness (-13 / 48) true)))))
          (Tree.witness (9 / 64) false)))
      (Tree.witness (9 / 64) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-31 / 48) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 145) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-31 / 48) true)
                  (Tree.split
                    (Tree.witness (-96 / 73) false)
                    (Tree.split
                      (Tree.witness (-4 / 3) false)
                      (Tree.witness (-31 / 48) true))))
                (Tree.witness (-192 / 145) false))
              (Tree.witness (-61 / 96) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-31 / 48) true)
                  (Tree.witness (-53 / 192) true))
                (Tree.witness (13 / 96) false))
              (Tree.witness (-41 / 64) true))
            (Tree.witness (-41 / 64) true))))
      (Tree.split
        (Tree.witness (-41 / 64) true)
        (Tree.split
          (Tree.witness (-192 / 145) false)
          (Tree.witness (13 / 96) false)))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLLLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLLLRLLLTree : Tree :=
  (Tree.witness (-125 / 192) true)

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLLLRLLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (5 / 16), (21 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (5 / 16), (21 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLLLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLLLRLLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (7 / 48) false)
          (Tree.witness (-41 / 64) true))
        (Tree.witness (-41 / 64) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-53 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-53 / 192) true)
                    (Tree.witness (192 / 43) true))
                  (Tree.witness (9 / 64) false))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (9 / 64) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-61 / 96) true)
                (Tree.witness (-53 / 192) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-13 / 48) true)
                      (Tree.witness (-41 / 64) true))
                    (Tree.witness (-41 / 64) true))
                  (Tree.witness (-41 / 64) true))
                (Tree.witness (-53 / 192) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (-53 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-41 / 64) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (9 / 64) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-41 / 64) true)
                (Tree.witness (-53 / 192) true))
              (Tree.witness (13 / 96) false))
            (Tree.split
              (Tree.witness (-61 / 96) true)
              (Tree.witness (9 / 64) false))))))
    (Tree.split
      (Tree.witness (13 / 96) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-53 / 192) true)
          (Tree.split
            (Tree.witness (9 / 64) false)
            (Tree.split
              (Tree.split
                (Tree.witness (9 / 64) false)
                (Tree.witness (-53 / 192) true))
              (Tree.witness (9 / 64) false))))
        (Tree.witness (13 / 96) false))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLLLRLLRLLL : Exterior false true false (⟨(-5 / 32), (-19 / 128), (-21 / 64), (-41 / 128), (9 / 16), (73 / 128), (11 / 16), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-19 / 128), (-21 / 64), (-41 / 128), (9 / 16), (73 / 128), (11 / 16), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLLLRLLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLLLRLLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-31 / 48) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-61 / 96) true)
                (Tree.witness (-9 / 32) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-53 / 192) true)
                    (Tree.witness (-41 / 64) true))
                  (Tree.witness (-41 / 64) true))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.witness (-121 / 192) true)
              (Tree.split
                (Tree.witness (-31 / 48) true)
                (Tree.witness (-53 / 192) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-121 / 192) true)
              (Tree.split
                (Tree.witness (-31 / 48) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-53 / 192) true)
                    (Tree.witness (-61 / 96) true))
                  (Tree.witness (-41 / 64) true))))
            (Tree.witness (-31 / 48) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-61 / 96) true)
              (Tree.split
                (Tree.witness (-31 / 48) true)
                (Tree.witness (-9 / 32) true)))
            (Tree.witness (-31 / 48) true))
          (Tree.witness (-31 / 48) true))))
    (Tree.split
      (Tree.witness (-31 / 48) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (9 / 64) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-13 / 48) true))
            (Tree.witness (-4 / 3) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-31 / 48) true)
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.witness (-61 / 96) true)))
              (Tree.split
                (Tree.witness (-41 / 64) true)
                (Tree.witness (-13 / 48) true)))
            (Tree.witness (-41 / 64) true)))
        (Tree.split
          (Tree.witness (9 / 64) false)
          (Tree.witness (-41 / 64) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLLLRLLRLLR : Exterior false true false (⟨(-5 / 32), (-19 / 128), (-21 / 64), (-41 / 128), (73 / 128), (37 / 64), (11 / 16), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-19 / 128), (-21 / 64), (-41 / 128), (73 / 128), (37 / 64), (11 / 16), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLLLRLLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLLLRLLRLL : Exterior false true false (⟨(-5 / 32), (-19 / 128), (-21 / 64), (-41 / 128), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-19 / 128), (-21 / 64), (-41 / 128), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) 2 = (⟨(-5 / 32), (-19 / 128), (-21 / 64), (-41 / 128), (9 / 16), (73 / 128), (11 / 16), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-19 / 128), (-21 / 64), (-41 / 128), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) 2 = (⟨(-5 / 32), (-19 / 128), (-21 / 64), (-41 / 128), (73 / 128), (37 / 64), (11 / 16), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-19 / 128), (-21 / 64), (-41 / 128), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLLLRLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLLLRLLRLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLLLRLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-31 / 48) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 43) true)
              (Tree.split
                (Tree.witness (192 / 43) true)
                (Tree.split
                  (Tree.witness (-31 / 48) true)
                  (Tree.witness (192 / 43) true))))
            (Tree.witness (192 / 43) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-61 / 96) true)
                (Tree.witness (9 / 64) false))
              (Tree.witness (-31 / 48) true))
            (Tree.witness (-31 / 48) true))))
      (Tree.split
        (Tree.witness (-31 / 48) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (13 / 96) false)
                  (Tree.witness (192 / 43) true))
                (Tree.witness (13 / 96) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-31 / 48) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-13 / 48) true)
                      (Tree.witness (192 / 43) true))
                    (Tree.witness (-61 / 96) true)))
                (Tree.witness (9 / 64) false)))
            (Tree.split
              (Tree.witness (192 / 43) true)
              (Tree.witness (-41 / 64) true)))
          (Tree.witness (9 / 64) false))))
    (Tree.witness (-41 / 64) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLLLRLLRLR : Exterior false true false (⟨(-5 / 32), (-19 / 128), (-41 / 128), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-19 / 128), (-41 / 128), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLLLRLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLLLRLLRL : Exterior false true false (⟨(-5 / 32), (-19 / 128), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-19 / 128), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) 1 = (⟨(-5 / 32), (-19 / 128), (-21 / 64), (-41 / 128), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-19 / 128), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) 1 = (⟨(-5 / 32), (-19 / 128), (-41 / 128), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-19 / 128), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLLLRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLLLRLLRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLLLRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (13 / 96) false)
      (Tree.witness (-31 / 48) true))
    (Tree.witness (-31 / 48) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLLLRLLRR : Exterior false true false (⟨(-19 / 128), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-19 / 128), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLLLRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLLLRLLR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) 0 = (⟨(-5 / 32), (-19 / 128), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) 0 = (⟨(-19 / 128), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLLLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLLLRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLLLRLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (5 / 16), (11 / 32)⟩ : Box) 4 = (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (5 / 16), (11 / 32)⟩ : Box) 4 = (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (5 / 16), (11 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLLLRLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLLLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (15679283 / 100000000) false)
    (Tree.split
      (Tree.split
        (Tree.witness (9 / 64) false)
        (Tree.split
          (Tree.witness (13 / 96) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-21 / 32) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (9 / 64) false)
                    (Tree.witness (-31 / 48) true))
                  (Tree.witness (-31 / 48) true))
                (Tree.witness (-31 / 48) true)))
            (Tree.witness (13 / 96) false))))
      (Tree.witness (25 / 192) false)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLLLRLR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLLLRL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) 3 = (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) 3 = (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLLLRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLLLRRTree : Tree :=
  (Tree.split
    (Tree.witness (-41 / 64) true)
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.witness (-4 / 3) false)
        (Tree.witness (-125 / 192) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLLLRR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLLLR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) 2 = (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) 2 = (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) 1 = (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) 1 = (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLLRTree : Tree :=
  (Tree.split
    (Tree.witness (9 / 64) false)
    (Tree.split
      (Tree.witness (13 / 96) false)
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLLR : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-9 / 64), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) 0 = (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) 0 = (⟨(-9 / 64), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-53 / 192) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-41 / 64) true)
                  (Tree.witness (-7 / 24) true))
                (Tree.split
                  (Tree.witness (-61 / 96) true)
                  (Tree.witness (-1638027 / 6250000) true))))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-9 / 32) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-53 / 192) true)
                    (Tree.witness (-31 / 48) true))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-53 / 192) true)))))
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRLLLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-53 / 192) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-31 / 48) true)
                  (Tree.witness (-55 / 192) true))
                (Tree.witness (-53 / 192) true)))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.witness (-53 / 192) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRLLLLL : Exterior false true false (⟨(-5 / 32), (-19 / 128), (-21 / 64), (-41 / 128), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (11 / 32), (23 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-19 / 128), (-21 / 64), (-41 / 128), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (11 / 32), (23 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRLLLLRLTree : Tree :=
  (Tree.split
    (Tree.witness (192 / 43) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-53 / 192) true)
          (Tree.witness (192 / 43) true))
        (Tree.split
          (Tree.witness (-53 / 192) true)
          (Tree.witness (192 / 43) true)))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRLLLLRL : Exterior false true false (⟨(-5 / 32), (-19 / 128), (-41 / 128), (-5 / 16), (9 / 16), (73 / 128), (11 / 16), (45 / 64), (11 / 32), (23 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-19 / 128), (-41 / 128), (-5 / 16), (9 / 16), (73 / 128), (11 / 16), (45 / 64), (11 / 32), (23 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRLLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRLLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 43) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 43) true)
                  (Tree.witness (-61 / 96) true))
                (Tree.witness (-9 / 32) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-41 / 64) true)
                (Tree.witness (-9 / 32) true))
              (Tree.split
                (Tree.witness (-41 / 64) true)
                (Tree.witness (-9 / 32) true))))
          (Tree.witness (192 / 43) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-31 / 48) true)
                (Tree.witness (-9 / 32) true))
              (Tree.split
                (Tree.witness (-41 / 64) true)
                (Tree.witness (-9 / 32) true)))
            (Tree.witness (-41 / 64) true))
          (Tree.witness (-41 / 64) true)))
      (Tree.witness (-53 / 192) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.split
                    (Tree.witness (-53 / 192) true)
                    (Tree.witness (-41 / 64) true)))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-13 / 48) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-41 / 64) true)
                (Tree.witness (-9 / 32) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-53 / 192) true)
                    (Tree.witness (-41 / 64) true))
                  (Tree.witness (-31 / 48) true))
                (Tree.witness (-9 / 32) true))))
          (Tree.split
            (Tree.witness (48 / 11) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-31 / 48) true)
                (Tree.witness (192 / 43) true))
              (Tree.split
                (Tree.witness (-31 / 48) true)
                (Tree.split
                  (Tree.witness (48 / 11) true)
                  (Tree.witness (-41 / 64) true))))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-41 / 64) true)
                (Tree.witness (-9 / 32) true))
              (Tree.split
                (Tree.witness (-61 / 96) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.witness (-61 / 96) true)
              (Tree.split
                (Tree.witness (-31 / 48) true)
                (Tree.witness (-53 / 192) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-61 / 96) true)
              (Tree.split
                (Tree.witness (-125 / 192) true)
                (Tree.witness (48 / 11) true)))
            (Tree.witness (-31 / 48) true))))
      (Tree.witness (-53 / 192) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRLLLLRR : Exterior false true false (⟨(-5 / 32), (-19 / 128), (-41 / 128), (-5 / 16), (73 / 128), (37 / 64), (11 / 16), (45 / 64), (11 / 32), (23 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-19 / 128), (-41 / 128), (-5 / 16), (73 / 128), (37 / 64), (11 / 16), (45 / 64), (11 / 32), (23 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRLLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRLLLLR : Exterior false true false (⟨(-5 / 32), (-19 / 128), (-41 / 128), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (11 / 32), (23 / 64)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-19 / 128), (-41 / 128), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (11 / 32), (23 / 64)⟩ : Box) 2 = (⟨(-5 / 32), (-19 / 128), (-41 / 128), (-5 / 16), (9 / 16), (73 / 128), (11 / 16), (45 / 64), (11 / 32), (23 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-19 / 128), (-41 / 128), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (11 / 32), (23 / 64)⟩ : Box) 2 = (⟨(-5 / 32), (-19 / 128), (-41 / 128), (-5 / 16), (73 / 128), (37 / 64), (11 / 16), (45 / 64), (11 / 32), (23 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-19 / 128), (-41 / 128), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (11 / 32), (23 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRLLLL : Exterior false true false (⟨(-5 / 32), (-19 / 128), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (11 / 32), (23 / 64)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-19 / 128), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (11 / 32), (23 / 64)⟩ : Box) 1 = (⟨(-5 / 32), (-19 / 128), (-21 / 64), (-41 / 128), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (11 / 32), (23 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-19 / 128), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (11 / 32), (23 / 64)⟩ : Box) 1 = (⟨(-5 / 32), (-19 / 128), (-41 / 128), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (11 / 32), (23 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-19 / 128), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (11 / 32), (23 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRLLLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-9 / 32) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.split
                (Tree.witness (-53 / 192) true)
                (Tree.witness (-41 / 64) true)))
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.witness (-31 / 48) true)))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-53 / 192) true)
                (Tree.witness (-61 / 96) true)))
            (Tree.witness (13 / 96) false))
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-53 / 192) true)
                (Tree.split
                  (Tree.witness (192 / 43) true)
                  (Tree.split
                    (Tree.witness (-31 / 48) true)
                    (Tree.witness (-9 / 32) true))))
              (Tree.witness (192 / 43) true))
            (Tree.split
              (Tree.split
                (Tree.witness (13 / 96) false)
                (Tree.witness (-31 / 48) true))
              (Tree.witness (-31 / 48) true)))
          (Tree.witness (-9 / 32) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (9 / 64) false)
              (Tree.split
                (Tree.witness (13 / 96) false)
                (Tree.witness (-61 / 96) true)))
            (Tree.witness (13 / 96) false))
          (Tree.witness (-9 / 32) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-41 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-55 / 192) true)
              (Tree.witness (192 / 43) true))
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.witness (-41 / 64) true))))
        (Tree.split
          (Tree.witness (-61 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-55 / 192) true)
              (Tree.split
                (Tree.witness (-9 / 32) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-31 / 48) true)
                    (Tree.witness (-55 / 192) true))
                  (Tree.split
                    (Tree.witness (-31 / 48) true)
                    (Tree.witness (-55 / 192) true)))))
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.split
                (Tree.witness (-53 / 192) true)
                (Tree.witness (-31 / 48) true))))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRLLLR : Exterior false true false (⟨(-19 / 128), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (11 / 32), (23 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-19 / 128), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (11 / 32), (23 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRLLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (11 / 32), (23 / 64)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (11 / 32), (23 / 64)⟩ : Box) 0 = (⟨(-5 / 32), (-19 / 128), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (11 / 32), (23 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (11 / 32), (23 / 64)⟩ : Box) 0 = (⟨(-19 / 128), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (11 / 32), (23 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (11 / 32), (23 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRLLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRLLRTree : Tree :=
  (Tree.witness (-7 / 24) true)

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRLLR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (23 / 64), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (23 / 64), (3 / 8)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (11 / 32), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (11 / 32), (3 / 8)⟩ : Box) 4 = (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (11 / 32), (23 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (11 / 32), (3 / 8)⟩ : Box) 4 = (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (23 / 64), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (11 / 32), (3 / 8)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRLRLLLTree : Tree :=
  (Tree.witness (-53 / 192) true)

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRLRLLL : Exterior false true false (⟨(-5 / 32), (-19 / 128), (-21 / 64), (-41 / 128), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (11 / 32), (23 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-19 / 128), (-21 / 64), (-41 / 128), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (11 / 32), (23 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRLRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-13 / 48) true)
            (Tree.split
              (Tree.witness (192 / 43) true)
              (Tree.split
                (Tree.witness (9 / 64) false)
                (Tree.witness (-1638027 / 6250000) true)))))
        (Tree.witness (9 / 64) false))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.witness (9 / 64) false)
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRLRLLRL : Exterior false true false (⟨(-5 / 32), (-19 / 128), (-41 / 128), (-5 / 16), (9 / 16), (73 / 128), (45 / 64), (23 / 32), (11 / 32), (23 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-19 / 128), (-41 / 128), (-5 / 16), (9 / 16), (73 / 128), (45 / 64), (23 / 32), (11 / 32), (23 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRLRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRLRLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-53 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.witness (-41 / 64) true))
                (Tree.witness (-41 / 64) true))
              (Tree.witness (-9 / 32) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-4 / 3) false)
                (Tree.witness (-61 / 96) true))
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-13 / 48) true)
                    (Tree.witness (-41 / 64) true))
                  (Tree.witness (-41 / 64) true))
                (Tree.witness (-41 / 64) true))
              (Tree.witness (-53 / 192) true))
            (Tree.split
              (Tree.witness (9 / 64) false)
              (Tree.witness (-53 / 192) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-31 / 48) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.witness (48 / 11) true))
                (Tree.witness (-61 / 96) true)))
            (Tree.split
              (Tree.witness (-31 / 48) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.split
                    (Tree.witness (-53 / 192) true)
                    (Tree.witness (-41 / 64) true)))
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.witness (-41 / 64) true)))))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (13 / 96) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-13 / 48) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-31 / 48) true)
              (Tree.witness (-53 / 192) true))
            (Tree.witness (9 / 64) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-31 / 48) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-9 / 32) true)
                  (Tree.witness (-61 / 96) true))
                (Tree.witness (-41 / 64) true)))
            (Tree.witness (9 / 64) false))
          (Tree.witness (-41 / 64) true))))
    (Tree.witness (-9 / 32) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRLRLLRRL : Exterior false true false (⟨(-5 / 32), (-19 / 128), (-41 / 128), (-5 / 16), (73 / 128), (37 / 64), (45 / 64), (91 / 128), (11 / 32), (23 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-19 / 128), (-41 / 128), (-5 / 16), (73 / 128), (37 / 64), (45 / 64), (91 / 128), (11 / 32), (23 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRLRLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRLRLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (9 / 64) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-13 / 48) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (13 / 96) false)
              (Tree.witness (-53 / 192) true))
            (Tree.witness (13 / 96) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-41 / 64) true)
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.witness (9 / 64) false)))
            (Tree.witness (9 / 64) false))))
      (Tree.witness (13 / 96) false))
    (Tree.witness (-9 / 32) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRLRLLRRR : Exterior false true false (⟨(-5 / 32), (-19 / 128), (-41 / 128), (-5 / 16), (73 / 128), (37 / 64), (91 / 128), (23 / 32), (11 / 32), (23 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-19 / 128), (-41 / 128), (-5 / 16), (73 / 128), (37 / 64), (91 / 128), (23 / 32), (11 / 32), (23 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRLRLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRLRLLRR : Exterior false true false (⟨(-5 / 32), (-19 / 128), (-41 / 128), (-5 / 16), (73 / 128), (37 / 64), (45 / 64), (23 / 32), (11 / 32), (23 / 64)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-19 / 128), (-41 / 128), (-5 / 16), (73 / 128), (37 / 64), (45 / 64), (23 / 32), (11 / 32), (23 / 64)⟩ : Box) 3 = (⟨(-5 / 32), (-19 / 128), (-41 / 128), (-5 / 16), (73 / 128), (37 / 64), (45 / 64), (91 / 128), (11 / 32), (23 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-19 / 128), (-41 / 128), (-5 / 16), (73 / 128), (37 / 64), (45 / 64), (23 / 32), (11 / 32), (23 / 64)⟩ : Box) 3 = (⟨(-5 / 32), (-19 / 128), (-41 / 128), (-5 / 16), (73 / 128), (37 / 64), (91 / 128), (23 / 32), (11 / 32), (23 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-19 / 128), (-41 / 128), (-5 / 16), (73 / 128), (37 / 64), (45 / 64), (23 / 32), (11 / 32), (23 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRLRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRLRLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRLRLLR : Exterior false true false (⟨(-5 / 32), (-19 / 128), (-41 / 128), (-5 / 16), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (11 / 32), (23 / 64)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-19 / 128), (-41 / 128), (-5 / 16), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (11 / 32), (23 / 64)⟩ : Box) 2 = (⟨(-5 / 32), (-19 / 128), (-41 / 128), (-5 / 16), (9 / 16), (73 / 128), (45 / 64), (23 / 32), (11 / 32), (23 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-19 / 128), (-41 / 128), (-5 / 16), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (11 / 32), (23 / 64)⟩ : Box) 2 = (⟨(-5 / 32), (-19 / 128), (-41 / 128), (-5 / 16), (73 / 128), (37 / 64), (45 / 64), (23 / 32), (11 / 32), (23 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-19 / 128), (-41 / 128), (-5 / 16), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (11 / 32), (23 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRLRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRLRLL : Exterior false true false (⟨(-5 / 32), (-19 / 128), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (11 / 32), (23 / 64)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-19 / 128), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (11 / 32), (23 / 64)⟩ : Box) 1 = (⟨(-5 / 32), (-19 / 128), (-21 / 64), (-41 / 128), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (11 / 32), (23 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-19 / 128), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (11 / 32), (23 / 64)⟩ : Box) 1 = (⟨(-5 / 32), (-19 / 128), (-41 / 128), (-5 / 16), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (11 / 32), (23 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-19 / 128), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (11 / 32), (23 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRLRLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.split
          (Tree.witness (13 / 96) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (-13 / 48) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (13 / 96) false)
          (Tree.witness (-9 / 32) true))
        (Tree.witness (13 / 96) false))
      (Tree.split
        (Tree.split
          (Tree.witness (9 / 64) false)
          (Tree.split
            (Tree.witness (-53 / 192) true)
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.split
                (Tree.witness (-53 / 192) true)
                (Tree.witness (-41 / 64) true)))))
        (Tree.witness (9 / 64) false))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRLRLR : Exterior false true false (⟨(-19 / 128), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (11 / 32), (23 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-19 / 128), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (11 / 32), (23 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRLRL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (11 / 32), (23 / 64)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (11 / 32), (23 / 64)⟩ : Box) 0 = (⟨(-5 / 32), (-19 / 128), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (11 / 32), (23 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (11 / 32), (23 / 64)⟩ : Box) 0 = (⟨(-19 / 128), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (11 / 32), (23 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (11 / 32), (23 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRLRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRLRRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRLRR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (23 / 64), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (23 / 64), (3 / 8)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRLR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 4 = (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (11 / 32), (23 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 4 = (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (23 / 64), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 3 = (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 3 = (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-9 / 32) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-41 / 64) true)
                  (Tree.witness (-55 / 192) true))
                (Tree.split
                  (Tree.witness (-41 / 64) true)
                  (Tree.witness (-55 / 192) true)))
              (Tree.witness (-61 / 96) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.witness (-41 / 64) true))
            (Tree.witness (-41 / 64) true)))
        (Tree.witness (-55 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-9 / 32) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-41 / 64) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-13 / 48) true))
              (Tree.witness (-192 / 145) false)))
          (Tree.split
            (Tree.witness (-53 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-61 / 96) true)
                (Tree.split
                  (Tree.witness (-31 / 48) true)
                  (Tree.witness (-9 / 32) true)))
              (Tree.witness (-31 / 48) true))))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-61 / 96) true)
        (Tree.witness (-9 / 32) true))
      (Tree.split
        (Tree.witness (-192 / 145) false)
        (Tree.witness (-9 / 32) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRRLLLL : Exterior false true false (⟨(-5 / 32), (-19 / 128), (-21 / 64), (-41 / 128), (37 / 64), (19 / 32), (11 / 16), (45 / 64), (11 / 32), (23 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-19 / 128), (-21 / 64), (-41 / 128), (37 / 64), (19 / 32), (11 / 16), (45 / 64), (11 / 32), (23 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-61 / 96) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-9 / 32) true)
            (Tree.split
              (Tree.witness (192 / 43) true)
              (Tree.split
                (Tree.witness (-121 / 192) true)
                (Tree.split
                  (Tree.witness (-31 / 48) true)
                  (Tree.witness (-9 / 32) true)))))
          (Tree.split
            (Tree.witness (-9 / 32) true)
            (Tree.split
              (Tree.witness (48 / 11) true)
              (Tree.witness (-31 / 48) true)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-31 / 48) true)
                  (Tree.split
                    (Tree.witness (-53 / 192) true)
                    (Tree.witness (-41 / 64) true)))
                (Tree.split
                  (Tree.witness (-31 / 48) true)
                  (Tree.witness (-53 / 192) true)))
              (Tree.witness (-31 / 48) true))
            (Tree.witness (-31 / 48) true))
          (Tree.witness (-31 / 48) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-9 / 32) true)
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 11) true)
                (Tree.witness (-53 / 192) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-31 / 48) true)
                  (Tree.witness (-9 / 32) true))
                (Tree.split
                  (Tree.witness (-41 / 64) true)
                  (Tree.witness (-9 / 32) true)))))
          (Tree.split
            (Tree.witness (-9 / 32) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-31 / 48) true)
                  (Tree.witness (-55 / 192) true))
                (Tree.split
                  (Tree.witness (-31 / 48) true)
                  (Tree.witness (-55 / 192) true)))
              (Tree.witness (-41 / 64) true))))))
    (Tree.split
      (Tree.split
        (Tree.witness (-125 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-121 / 192) true)
                (Tree.witness (-4 / 3) false))
              (Tree.witness (-41 / 64) true))
            (Tree.witness (-41 / 64) true))
          (Tree.witness (-31 / 48) true)))
      (Tree.split
        (Tree.witness (-125 / 192) true)
        (Tree.split
          (Tree.witness (-4 / 3) false)
          (Tree.witness (-41 / 64) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRRLLLR : Exterior false true false (⟨(-5 / 32), (-19 / 128), (-41 / 128), (-5 / 16), (37 / 64), (19 / 32), (11 / 16), (45 / 64), (11 / 32), (23 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-19 / 128), (-41 / 128), (-5 / 16), (37 / 64), (19 / 32), (11 / 16), (45 / 64), (11 / 32), (23 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRRLLL : Exterior false true false (⟨(-5 / 32), (-19 / 128), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (11 / 16), (45 / 64), (11 / 32), (23 / 64)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-19 / 128), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (11 / 16), (45 / 64), (11 / 32), (23 / 64)⟩ : Box) 1 = (⟨(-5 / 32), (-19 / 128), (-21 / 64), (-41 / 128), (37 / 64), (19 / 32), (11 / 16), (45 / 64), (11 / 32), (23 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-19 / 128), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (11 / 16), (45 / 64), (11 / 32), (23 / 64)⟩ : Box) 1 = (⟨(-5 / 32), (-19 / 128), (-41 / 128), (-5 / 16), (37 / 64), (19 / 32), (11 / 16), (45 / 64), (11 / 32), (23 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-19 / 128), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (11 / 16), (45 / 64), (11 / 32), (23 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRRLLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-41 / 64) true)
          (Tree.witness (-55 / 192) true))
        (Tree.split
          (Tree.witness (-61 / 96) true)
          (Tree.witness (-55 / 192) true)))
      (Tree.split
        (Tree.witness (-61 / 96) true)
        (Tree.split
          (Tree.witness (-125 / 192) true)
          (Tree.split
            (Tree.witness (-53 / 192) true)
            (Tree.witness (-31 / 48) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-61 / 96) true)
        (Tree.split
          (Tree.witness (-21 / 32) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-9 / 32) true)
                (Tree.witness (-41 / 64) true))
              (Tree.witness (-31 / 48) true))
            (Tree.witness (-31 / 48) true))))
      (Tree.witness (-125 / 192) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRRLLR : Exterior false true false (⟨(-19 / 128), (-9 / 64), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (11 / 16), (45 / 64), (11 / 32), (23 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-19 / 128), (-9 / 64), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (11 / 16), (45 / 64), (11 / 32), (23 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRRLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (11 / 16), (45 / 64), (11 / 32), (23 / 64)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (11 / 16), (45 / 64), (11 / 32), (23 / 64)⟩ : Box) 0 = (⟨(-5 / 32), (-19 / 128), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (11 / 16), (45 / 64), (11 / 32), (23 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (11 / 16), (45 / 64), (11 / 32), (23 / 64)⟩ : Box) 0 = (⟨(-19 / 128), (-9 / 64), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (11 / 16), (45 / 64), (11 / 32), (23 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (11 / 16), (45 / 64), (11 / 32), (23 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRRLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-55 / 192) true)
    (Tree.split
      (Tree.witness (-7 / 24) true)
      (Tree.split
        (Tree.witness (-55 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.witness (-31 / 48) true))
            (Tree.witness (-19 / 64) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.witness (-41 / 64) true))
            (Tree.witness (-19 / 64) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRRLR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (11 / 16), (45 / 64), (23 / 64), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (11 / 16), (45 / 64), (23 / 64), (3 / 8)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRRL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (11 / 16), (45 / 64), (11 / 32), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (11 / 16), (45 / 64), (11 / 32), (3 / 8)⟩ : Box) 4 = (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (11 / 16), (45 / 64), (11 / 32), (23 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (11 / 16), (45 / 64), (11 / 32), (3 / 8)⟩ : Box) 4 = (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (11 / 16), (45 / 64), (23 / 64), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (11 / 16), (45 / 64), (11 / 32), (3 / 8)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-4 / 3) false)
          (Tree.split
            (Tree.witness (-53 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-31 / 48) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-13 / 48) true))
              (Tree.witness (-41 / 64) true))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 145) false)
          (Tree.witness (9 / 64) false))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-96 / 73) false)
        (Tree.witness (-9 / 32) true))
      (Tree.witness (-4 / 3) false)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRRRLLL : Exterior false true false (⟨(-5 / 32), (-19 / 128), (-21 / 64), (-41 / 128), (37 / 64), (19 / 32), (45 / 64), (23 / 32), (11 / 32), (23 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-19 / 128), (-21 / 64), (-41 / 128), (37 / 64), (19 / 32), (45 / 64), (23 / 32), (11 / 32), (23 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-31 / 48) true)
                  (Tree.witness (-53 / 192) true))
                (Tree.witness (-4 / 3) false))
              (Tree.witness (-41 / 64) true))
            (Tree.witness (-41 / 64) true))
          (Tree.witness (-41 / 64) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-9 / 32) true)
            (Tree.split
              (Tree.witness (-53 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-41 / 64) true)
                  (Tree.witness (-9 / 32) true))
                (Tree.split
                  (Tree.witness (-4 / 3) false)
                  (Tree.witness (-9 / 32) true)))))
          (Tree.split
            (Tree.witness (-9 / 32) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-41 / 64) true)
                  (Tree.witness (-55 / 192) true))
                (Tree.split
                  (Tree.witness (-61 / 96) true)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.split
                (Tree.witness (-61 / 96) true)
                (Tree.split
                  (Tree.witness (-125 / 192) true)
                  (Tree.witness (-9 / 32) true)))))))
      (Tree.split
        (Tree.split
          (Tree.witness (-4 / 3) false)
          (Tree.split
            (Tree.split
              (Tree.witness (9 / 64) false)
              (Tree.witness (-31 / 48) true))
            (Tree.witness (-125 / 192) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-53 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 145) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-13 / 48) true))))
          (Tree.split
            (Tree.witness (-9 / 32) true)
            (Tree.split
              (Tree.witness (-53 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-31 / 48) true)
                  (Tree.witness (-9 / 32) true))
                (Tree.split
                  (Tree.witness (-31 / 48) true)
                  (Tree.witness (-9 / 32) true))))))))
    (Tree.split
      (Tree.split
        (Tree.witness (-125 / 192) true)
        (Tree.split
          (Tree.witness (-192 / 145) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-61 / 96) true)
                (Tree.witness (-53 / 192) true))
              (Tree.witness (-31 / 48) true))
            (Tree.witness (-31 / 48) true))))
      (Tree.witness (-4 / 3) false)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRRRLLR : Exterior false true false (⟨(-5 / 32), (-19 / 128), (-41 / 128), (-5 / 16), (37 / 64), (19 / 32), (45 / 64), (23 / 32), (11 / 32), (23 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-19 / 128), (-41 / 128), (-5 / 16), (37 / 64), (19 / 32), (45 / 64), (23 / 32), (11 / 32), (23 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRRRLL : Exterior false true false (⟨(-5 / 32), (-19 / 128), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (45 / 64), (23 / 32), (11 / 32), (23 / 64)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-19 / 128), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (45 / 64), (23 / 32), (11 / 32), (23 / 64)⟩ : Box) 1 = (⟨(-5 / 32), (-19 / 128), (-21 / 64), (-41 / 128), (37 / 64), (19 / 32), (45 / 64), (23 / 32), (11 / 32), (23 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-19 / 128), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (45 / 64), (23 / 32), (11 / 32), (23 / 64)⟩ : Box) 1 = (⟨(-5 / 32), (-19 / 128), (-41 / 128), (-5 / 16), (37 / 64), (19 / 32), (45 / 64), (23 / 32), (11 / 32), (23 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-19 / 128), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (45 / 64), (23 / 32), (11 / 32), (23 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRRRLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-53 / 192) true)
              (Tree.witness (-31 / 48) true))
            (Tree.witness (-31 / 48) true))
          (Tree.witness (-55 / 192) true))
        (Tree.split
          (Tree.witness (13 / 96) false)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-125 / 192) true)
          (Tree.split
            (Tree.witness (-9 / 32) true)
            (Tree.witness (-41 / 64) true)))
        (Tree.split
          (Tree.witness (-125 / 192) true)
          (Tree.witness (-53 / 192) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-125 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-53 / 192) true)
              (Tree.witness (-61 / 96) true))
            (Tree.witness (-41 / 64) true)))
        (Tree.split
          (Tree.witness (-125 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-125 / 192) true)
                    (Tree.witness (-9 / 32) true))
                  (Tree.witness (13 / 96) false))
                (Tree.witness (-31 / 48) true)))
            (Tree.witness (13 / 96) false))))
      (Tree.witness (-31 / 48) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRRRLR : Exterior false true false (⟨(-19 / 128), (-9 / 64), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (45 / 64), (23 / 32), (11 / 32), (23 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-19 / 128), (-9 / 64), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (45 / 64), (23 / 32), (11 / 32), (23 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRRRL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (45 / 64), (23 / 32), (11 / 32), (23 / 64)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (45 / 64), (23 / 32), (11 / 32), (23 / 64)⟩ : Box) 0 = (⟨(-5 / 32), (-19 / 128), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (45 / 64), (23 / 32), (11 / 32), (23 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (45 / 64), (23 / 32), (11 / 32), (23 / 64)⟩ : Box) 0 = (⟨(-19 / 128), (-9 / 64), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (45 / 64), (23 / 32), (11 / 32), (23 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (45 / 64), (23 / 32), (11 / 32), (23 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRRRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (-55 / 192) true)
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.witness (-55 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.split
                (Tree.witness (-55 / 192) true)
                (Tree.witness (-31 / 48) true)))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.witness (-9 / 32) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRRRR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (45 / 64), (23 / 32), (23 / 64), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (45 / 64), (23 / 32), (23 / 64), (3 / 8)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRRR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (45 / 64), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (45 / 64), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 4 = (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (45 / 64), (23 / 32), (11 / 32), (23 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (45 / 64), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 4 = (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (45 / 64), (23 / 32), (23 / 64), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (45 / 64), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 3 = (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (11 / 16), (45 / 64), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 3 = (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (45 / 64), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 2 = (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 2 = (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 1 = (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 1 = (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-53 / 192) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-55 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-31 / 48) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-41 / 64) true)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.split
                (Tree.witness (-41 / 64) true)
                (Tree.split
                  (Tree.witness (-21 / 32) true)
                  (Tree.witness (-55 / 192) true)))))
          (Tree.split
            (Tree.witness (-9 / 32) true)
            (Tree.witness (-61 / 96) true)))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.witness (9 / 64) false)
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRRL : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-11 / 32), (-21 / 64), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-9 / 64), (-1 / 8), (-11 / 32), (-21 / 64), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (13 / 96) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (13 / 96) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-31 / 48) true)
                (Tree.witness (-55 / 192) true))
              (Tree.witness (9 / 64) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-31 / 48) true)
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.witness (13 / 96) false)))
              (Tree.witness (13 / 96) false))
            (Tree.split
              (Tree.witness (-41 / 64) true)
              (Tree.split
                (Tree.witness (-21 / 32) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-9 / 32) true)
                    (Tree.witness (-31 / 48) true))
                  (Tree.witness (-31 / 48) true))))))
        (Tree.witness (13 / 96) false))
      (Tree.witness (-55 / 192) true))
    (Tree.split
      (Tree.witness (13 / 96) false)
      (Tree.witness (-55 / 192) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRRRL : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-9 / 64), (-1 / 8), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-41 / 64) true)
              (Tree.split
                (Tree.witness (-21 / 32) true)
                (Tree.witness (-9 / 32) true)))
            (Tree.witness (-125 / 192) true))
          (Tree.witness (-125 / 192) true))
        (Tree.witness (-21 / 32) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-7 / 24) true)
          (Tree.split
            (Tree.witness (-9 / 32) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-125 / 192) true)
                (Tree.witness (-19 / 64) true))
              (Tree.split
                (Tree.witness (-125 / 192) true)
                (Tree.witness (-19 / 64) true)))))
        (Tree.split
          (Tree.witness (-55 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-21 / 32) true)
                (Tree.witness (-19 / 64) true))
              (Tree.split
                (Tree.witness (-125 / 192) true)
                (Tree.witness (-19 / 64) true)))
            (Tree.witness (-125 / 192) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (13 / 96) false)
            (Tree.witness (-31 / 48) true))
          (Tree.witness (-125 / 192) true))
        (Tree.witness (-125 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-7 / 24) true)
          (Tree.split
            (Tree.witness (-9 / 32) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-31 / 48) true)
                (Tree.witness (-7 / 24) true))
              (Tree.split
                (Tree.witness (-31 / 48) true)
                (Tree.witness (-7 / 24) true)))))
        (Tree.split
          (Tree.witness (-55 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-125 / 192) true)
                (Tree.witness (-19 / 64) true))
              (Tree.witness (13 / 96) false))
            (Tree.witness (-41 / 64) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRRRR : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-9 / 64), (-1 / 8), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRRR : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-21 / 64), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-9 / 64), (-1 / 8), (-21 / 64), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 2 = (⟨(-9 / 64), (-1 / 8), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-9 / 64), (-1 / 8), (-21 / 64), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 2 = (⟨(-9 / 64), (-1 / 8), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-9 / 64), (-1 / 8), (-21 / 64), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRR : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-9 / 64), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 1 = (⟨(-9 / 64), (-1 / 8), (-11 / 32), (-21 / 64), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-9 / 64), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 1 = (⟨(-9 / 64), (-1 / 8), (-21 / 64), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-9 / 64), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 0 = (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 0 = (⟨(-9 / 64), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (5 / 16), (3 / 8)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (5 / 16), (3 / 8)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (5 / 16), (3 / 8)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLLR)

public theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLL_checked : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (5 / 16), (3 / 8)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLL

end CFM.Six.PhaseCover
