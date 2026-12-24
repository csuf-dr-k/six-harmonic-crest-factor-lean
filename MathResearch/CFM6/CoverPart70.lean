module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover2RRLRRRLLLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-31 / 64) true)
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 167) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-91 / 192) true)
            (Tree.split
              (Tree.witness (-31 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 83) false)
                  (Tree.witness (-50000000 / 38852541) true))
                (Tree.witness (-43 / 96) true))))
          (Tree.witness (-1 / 2) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-97 / 192) true)
              (Tree.split
                (Tree.witness (192 / 167) false)
                (Tree.split
                  (Tree.witness (64 / 55) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (96 / 89) false)
                      (Tree.split
                        (Tree.witness (-1 / 2) true)
                        (Tree.witness (192 / 175) false)))
                    (Tree.witness (-103 / 192) true)))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 27) false)
                  (Tree.witness (-91 / 192) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-101 / 192) true)
                        (Tree.witness (8 / 7) false))
                      (Tree.witness (192 / 25) false))
                    (Tree.witness (-53 / 96) true))
                  (Tree.split
                    (Tree.witness (-3 / 32) false)
                    (Tree.witness (-35 / 64) true))))
              (Tree.split
                (Tree.witness (8 / 7) false)
                (Tree.split
                  (Tree.witness (64 / 55) false)
                  (Tree.split
                    (Tree.witness (-1 / 12) false)
                    (Tree.witness (47 / 48) false))))))
          (Tree.witness (31 / 32) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-95 / 192) true)
            (Tree.witness (-5 / 64) false))
          (Tree.witness (-13 / 24) true)))))

private theorem cover2RRLRRRLLLLL : Exterior true false true (⟨(1 / 2), (3 / 4), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (3 / 4), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 cover2RRLRRRLLLLLTree (by decide +kernel)

private def cover2RRLRRRLLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-95 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (16 / 13) false)
                (Tree.witness (-15 / 32) true))
              (Tree.split
                (Tree.witness (32 / 27) false)
                (Tree.witness (-31 / 64) true))))
          (Tree.split
            (Tree.witness (-85 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 155) false)
                (Tree.witness (-1 / 16) false))
              (Tree.split
                (Tree.witness (192 / 161) false)
                (Tree.witness (-7 / 96) false)))))
        (Tree.split
          (Tree.witness (-17 / 32) true)
          (Tree.split
            (Tree.witness (-103 / 192) true)
            (Tree.witness (1) false))))
      (Tree.witness (-91 / 192) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-25 / 48) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-7 / 96) false)
                  (Tree.witness (-13 / 24) true))
                (Tree.witness (-95 / 192) true))
              (Tree.witness (192 / 29) false)))
          (Tree.split
            (Tree.witness (-31 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 25) false)
                (Tree.witness (-1 / 12) false))
              (Tree.witness (96 / 13) false))))
        (Tree.witness (-53 / 96) true))
      (Tree.witness (-47 / 96) true)))

private theorem cover2RRLRRRLLLLRL : Exterior true false true (⟨(3 / 4), (1), (0), (1 / 4), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(3 / 4), (1), (0), (1 / 4), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 cover2RRLRRRLLLLRLTree (by decide +kernel)

private def cover2RRLRRRLLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (96 / 83) false)
      (Tree.split
        (Tree.witness (-7 / 96) false)
        (Tree.witness (192 / 179) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 27) false)
                (Tree.witness (-11 / 192) false))
              (Tree.split
                (Tree.witness (96 / 13) false)
                (Tree.witness (-5 / 64) false)))
            (Tree.split
              (Tree.witness (8 / 7) false)
              (Tree.split
                (Tree.witness (64 / 9) false)
                (Tree.split
                  (Tree.witness (-5 / 48) false)
                  (Tree.witness (95 / 96) false)))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 9) false)
                (Tree.witness (-17 / 192) false))
              (Tree.witness (64 / 9) false))
            (Tree.split
              (Tree.witness (192 / 167) false)
              (Tree.witness (48 / 7) false))))
        (Tree.witness (63 / 64) false))
      (Tree.split
        (Tree.witness (-19 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-53 / 96) true)
            (Tree.split
              (Tree.witness (31 / 32) false)
              (Tree.witness (-25 / 48) true)))
          (Tree.split
            (Tree.witness (-25 / 48) true)
            (Tree.split
              (Tree.witness (187 / 192) false)
              (Tree.split
                (Tree.witness (23 / 24) false)
                (Tree.witness (-33 / 64) true))))))))

private theorem cover2RRLRRRLLLLRR : Exterior true false true (⟨(3 / 4), (1), (1 / 4), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(3 / 4), (1), (1 / 4), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 cover2RRLRRRLLLLRRTree (by decide +kernel)


private theorem cover2RRLRRRLLLLR : Exterior true false true (⟨(3 / 4), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(3 / 4), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 = (⟨(3 / 4), (1), (0), (1 / 4), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(3 / 4), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 = (⟨(3 / 4), (1), (1 / 4), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(3 / 4), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover2RRLRRRLLLLRL) (hr.symm ▸ cover2RRLRRRLLLLRR)


private theorem cover2RRLRRRLLLL : Exterior true false true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(1 / 2), (3 / 4), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(3 / 4), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover2RRLRRRLLLLL) (hr.symm ▸ cover2RRLRRRLLLLR)

private def cover2RRLRRRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-19 / 32) true)
      (Tree.witness (59 / 64) false))
    (Tree.split
      (Tree.witness (-35 / 64) true)
      (Tree.witness (15 / 16) false)))

private theorem cover2RRLRRRLLLR : Exterior true false true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 0 cover2RRLRRRLLLRTree (by decide +kernel)


private theorem cover2RRLRRRLLL : Exterior true false true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover2RRLRRRLLLL) (hr.symm ▸ cover2RRLRRRLLLR)

private def cover2RRLRRRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (-15 / 32) true)
    (Tree.split
      (Tree.witness (-37 / 64) true)
      (Tree.split
        (Tree.witness (-7 / 12) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-103 / 192) true)
              (Tree.witness (-9 / 16) true))
            (Tree.witness (-55 / 96) true))
          (Tree.witness (-37 / 64) true)))))

private theorem cover2RRLRRRLLR : Exterior true false true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) 4 cover2RRLRRRLLRTree (by decide +kernel)


private theorem cover2RRLRRRLL : Exterior true false true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover2RRLRRRLLL) (hr.symm ▸ cover2RRLRRRLLR)

private def cover2RRLRRRLRLLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-49 / 96) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 29) false)
            (Tree.split
              (Tree.witness (-55 / 96) true)
              (Tree.split
                (Tree.witness (32 / 5) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-55 / 96) true)
                      (Tree.witness (-1) true))
                    (Tree.witness (32 / 5) false))
                  (Tree.witness (-60607241 / 100000000) true)))))
          (Tree.witness (48 / 7) false))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-109 / 192) true)
            (Tree.split
              (Tree.witness (-55 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-101 / 192) true)
                    (Tree.split
                      (Tree.witness (-103 / 192) true)
                      (Tree.split
                        (Tree.witness (-35 / 64) true)
                        (Tree.witness (-1) true))))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-13 / 24) true))))
          (Tree.split
            (Tree.witness (6) false)
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 5) false)
                (Tree.witness (-35 / 64) true))
              (Tree.split
                (Tree.witness (192 / 31) false)
                (Tree.split
                  (Tree.witness (-11 / 96) false)
                  (Tree.witness (25000000 / 5300587) false))))))
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover2RRLRRRLRLLLL : Exterior true false true (⟨(1 / 2), (3 / 4), (0), (1 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (3 / 4), (0), (1 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 cover2RRLRRRLRLLLLTree (by decide +kernel)

private def cover2RRLRRRLRLLLRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-101 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-9 / 16) true)
            (Tree.witness (192 / 25) false))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-53 / 96) true)
            (Tree.split
              (Tree.witness (-9 / 16) true)
              (Tree.split
                (Tree.witness (-103 / 192) true)
                (Tree.split
                  (Tree.witness (-64 / 63) true)
                  (Tree.witness (-17 / 32) true)))))
          (Tree.witness (-29 / 48) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-25 / 48) true)
                (Tree.split
                  (Tree.witness (-101 / 192) true)
                  (Tree.witness (-101 / 192) true)))
              (Tree.witness (192 / 173) false))
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 85) false)
                (Tree.witness (64 / 9) false))
              (Tree.witness (12 / 11) false)))
          (Tree.witness (-107 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-101 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (48 / 43) false)
                  (Tree.witness (-1 / 2) true))
                (Tree.witness (-192 / 179) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-47 / 96) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (-53 / 96) true))
                  (Tree.witness (-49 / 96) true)))
              (Tree.witness (-192 / 181) true)))
          (Tree.witness (-53 / 96) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (-7 / 12) true)))
                (Tree.witness (-1) true))
              (Tree.witness (-1) true))
            (Tree.witness (-1) true))
          (Tree.witness (-37 / 64) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (-55 / 96) true))
                  (Tree.witness (-101 / 192) true))
                (Tree.witness (-48 / 47) true))
              (Tree.witness (-48 / 47) true))
            (Tree.witness (-24 / 23) true))
          (Tree.witness (-109 / 192) true)))))

private theorem cover2RRLRRRLRLLLRLLLL : Exterior true false true (⟨(1 / 2), (5 / 8), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 4)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (5 / 8), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 4)⟩ : Box) 1 cover2RRLRRRLRLLLRLLLLTree (by decide +kernel)

private def cover2RRLRRRLRLLLRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (48 / 7) false)
        (Tree.split
          (Tree.witness (-19 / 192) false)
          (Tree.witness (-109 / 192) true)))
      (Tree.witness (192 / 29) false))
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 29) false)
        (Tree.split
          (Tree.witness (-3 / 32) false)
          (Tree.split
            (Tree.witness (96 / 91) false)
            (Tree.split
              (Tree.witness (-13 / 24) true)
              (Tree.witness (191 / 192) false)))))
      (Tree.split
        (Tree.witness (96 / 13) false)
        (Tree.split
          (Tree.witness (-96 / 95) true)
          (Tree.witness (32 / 5) false)))))

private theorem cover2RRLRRRLRLLLRLLLR : Exterior true false true (⟨(5 / 8), (3 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 4)⟩ : Box) :=
  check_sound true false true (⟨(5 / 8), (3 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 4)⟩ : Box) 1 cover2RRLRRRLRLLLRLLLRTree (by decide +kernel)


private theorem cover2RRLRRRLRLLLRLLL : Exterior true false true (⟨(1 / 2), (3 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (3 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 4)⟩ : Box) 0 = (⟨(1 / 2), (5 / 8), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (3 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 4)⟩ : Box) 0 = (⟨(5 / 8), (3 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (3 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover2RRLRRRLRLLLRLLLL) (hr.symm ▸ cover2RRLRRRLRLLLRLLLR)

private def cover2RRLRRRLRLLLRLLRTree : Tree :=
  (Tree.witness (-7 / 12) true)

private theorem cover2RRLRRRLRLLLRLLR : Exterior true false true (⟨(1 / 2), (3 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (3 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 4), (1 / 2)⟩ : Box) 0 cover2RRLRRRLRLLLRLLRTree (by decide +kernel)


private theorem cover2RRLRRRLRLLLRLL : Exterior true false true (⟨(1 / 2), (3 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (3 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 2)⟩ : Box) 4 = (⟨(1 / 2), (3 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (3 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 2)⟩ : Box) 4 = (⟨(1 / 2), (3 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (3 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover2RRLRRRLRLLLRLLL) (hr.symm ▸ cover2RRLRRRLRLLLRLLR)

private def cover2RRLRRRLRLLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-13 / 24) true)
        (Tree.split
          (Tree.witness (-91 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-3 / 32) false)
              (Tree.witness (-109 / 192) true))
            (Tree.witness (-49 / 96) true))))
      (Tree.split
        (Tree.witness (-5 / 48) false)
        (Tree.split
          (Tree.witness (-19 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1 / 8) false)
              (Tree.split
                (Tree.witness (-17 / 32) true)
                (Tree.witness (-23 / 192) false)))
            (Tree.witness (-13 / 96) false)))))
    (Tree.witness (-37 / 64) true))

private theorem cover2RRLRRRLRLLLRLR : Exterior true false true (⟨(1 / 2), (3 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (3 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) 4 cover2RRLRRRLRLLLRLRTree (by decide +kernel)


private theorem cover2RRLRRRLRLLLRL : Exterior true false true (⟨(1 / 2), (3 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (3 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 = (⟨(1 / 2), (3 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (3 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 = (⟨(1 / 2), (3 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (3 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover2RRLRRRLRLLLRLL) (hr.symm ▸ cover2RRLRRRLRLLLRLR)

private def cover2RRLRRRLRLLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-115 / 192) true)
                  (Tree.witness (-1) true))
                (Tree.witness (-1) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-9 / 16) true)
                  (Tree.witness (-48 / 47) true))
                (Tree.split
                  (Tree.witness (192 / 29) false)
                  (Tree.witness (-1) true)))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.witness (-187 / 192) true)
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.split
                (Tree.witness (-37 / 64) true)
                (Tree.witness (192 / 31) false))))
          (Tree.witness (-1) true)))
      (Tree.witness (32 / 5) false))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover2RRLRRRLRLLLRRL : Exterior true false true (⟨(1 / 2), (3 / 4), (1 / 4), (1 / 2), (-1 / 4), (0), (0), (1 / 4), (0), (1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (3 / 4), (1 / 4), (1 / 2), (-1 / 4), (0), (0), (1 / 4), (0), (1 / 2)⟩ : Box) 4 cover2RRLRRRLRLLLRRLTree (by decide +kernel)

private def cover2RRLRRRLRLLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-33 / 64) true)
                (Tree.witness (-5 / 48) false))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-103 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 63) true)
              (Tree.witness (-7 / 12) true))
            (Tree.split
              (Tree.witness (-19 / 192) false)
              (Tree.witness (-113 / 192) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-32 / 31) true)
              (Tree.split
                (Tree.witness (-55 / 96) true)
                (Tree.split
                  (Tree.witness (-113 / 192) true)
                  (Tree.split
                    (Tree.witness (-9 / 16) true)
                    (Tree.witness (-192 / 187) true)))))
            (Tree.split
              (Tree.witness (-23 / 192) false)
              (Tree.witness (-9 / 16) true)))
          (Tree.split
            (Tree.witness (-192 / 179) true)
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-37 / 64) true)
                  (Tree.witness (-96 / 89) true))
                (Tree.witness (-32 / 29) true))))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-11 / 96) false)
              (Tree.witness (-55 / 96) true))
            (Tree.witness (-25 / 192) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.witness (6) false))
            (Tree.split
              (Tree.witness (-1 / 8) false)
              (Tree.split
                (Tree.witness (-107 / 192) true)
                (Tree.witness (-1 / 8) false)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-37 / 64) true)
                    (Tree.witness (-96 / 91) true))
                  (Tree.witness (-192 / 181) true))
                (Tree.witness (-32 / 29) true)))
            (Tree.witness (-13 / 96) false))
          (Tree.witness (-96 / 91) true))))
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (25000000 / 5300587) false))
              (Tree.witness (25000000 / 5300587) false)))))))

private theorem cover2RRLRRRLRLLLRRR : Exterior true false true (⟨(1 / 2), (3 / 4), (1 / 4), (1 / 2), (-1 / 4), (0), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (3 / 4), (1 / 4), (1 / 2), (-1 / 4), (0), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) 4 cover2RRLRRRLRLLLRRRTree (by decide +kernel)


private theorem cover2RRLRRRLRLLLRR : Exterior true false true (⟨(1 / 2), (3 / 4), (1 / 4), (1 / 2), (-1 / 4), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (3 / 4), (1 / 4), (1 / 2), (-1 / 4), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 = (⟨(1 / 2), (3 / 4), (1 / 4), (1 / 2), (-1 / 4), (0), (0), (1 / 4), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (3 / 4), (1 / 4), (1 / 2), (-1 / 4), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 = (⟨(1 / 2), (3 / 4), (1 / 4), (1 / 2), (-1 / 4), (0), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (3 / 4), (1 / 4), (1 / 2), (-1 / 4), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover2RRLRRRLRLLLRRL) (hr.symm ▸ cover2RRLRRRLRLLLRRR)


private theorem cover2RRLRRRLRLLLR : Exterior true false true (⟨(1 / 2), (3 / 4), (1 / 4), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (3 / 4), (1 / 4), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 = (⟨(1 / 2), (3 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (3 / 4), (1 / 4), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 = (⟨(1 / 2), (3 / 4), (1 / 4), (1 / 2), (-1 / 4), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (3 / 4), (1 / 4), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover2RRLRRRLRLLLRL) (hr.symm ▸ cover2RRLRRRLRLLLRR)


private theorem cover2RRLRRRLRLLL : Exterior true false true (⟨(1 / 2), (3 / 4), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (3 / 4), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 = (⟨(1 / 2), (3 / 4), (0), (1 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (3 / 4), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 = (⟨(1 / 2), (3 / 4), (1 / 4), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (3 / 4), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover2RRLRRRLRLLLL) (hr.symm ▸ cover2RRLRRRLRLLLR)

private def cover2RRLRRRLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 31) false)
        (Tree.split
          (Tree.witness (-3 / 32) false)
          (Tree.witness (-113 / 192) true)))
      (Tree.witness (64 / 11) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (48 / 7) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-19 / 32) true)
              (Tree.split
                (Tree.witness (185 / 192) false)
                (Tree.witness (192 / 31) false)))
            (Tree.witness (192 / 31) false)))
        (Tree.split
          (Tree.witness (-23 / 192) false)
          (Tree.split
            (Tree.witness (-35 / 64) true)
            (Tree.split
              (Tree.witness (-9 / 16) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (16 / 3) false)
                  (Tree.witness (-17 / 32) true))
                (Tree.witness (192 / 35) false))))))
      (Tree.split
        (Tree.witness (192 / 31) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-23 / 192) false)
                (Tree.split
                  (Tree.witness (-12 / 11) true)
                  (Tree.witness (-13 / 96) false)))
              (Tree.witness (-64 / 57) true))
            (Tree.witness (192 / 31) false))
          (Tree.witness (16 / 3) false)))))

private theorem cover2RRLRRRLRLLR : Exterior true false true (⟨(3 / 4), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(3 / 4), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 cover2RRLRRRLRLLRTree (by decide +kernel)


private theorem cover2RRLRRRLRLL : Exterior true false true (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(1 / 2), (3 / 4), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(3 / 4), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover2RRLRRRLRLLL) (hr.symm ▸ cover2RRLRRRLRLLR)

private def cover2RRLRRRLRLRTree : Tree :=
  (Tree.witness (-115 / 192) true)

private theorem cover2RRLRRRLRLR : Exterior true false true (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 0 cover2RRLRRRLRLRTree (by decide +kernel)


private theorem cover2RRLRRRLRL : Exterior true false true (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover2RRLRRRLRLL) (hr.symm ▸ cover2RRLRRRLRLR)

private def cover2RRLRRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-13 / 24) true)
        (Tree.split
          (Tree.witness (-33 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-7 / 64) false)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-25 / 48) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (-103 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1 / 8) false)
              (Tree.witness (25000000 / 5300587) false))
            (Tree.witness (-35 / 64) true)))
        (Tree.split
          (Tree.witness (-25 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-29 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (-113 / 192) true)
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) false)
                      (Tree.witness (-113 / 192) true))))
                (Tree.witness (-9 / 64) false)))
            (Tree.witness (-1 / 6) false)))))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover2RRLRRRLRR : Exterior true false true (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) 4 cover2RRLRRRLRRTree (by decide +kernel)


private theorem cover2RRLRRRLR : Exterior true false true (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover2RRLRRRLRL) (hr.symm ▸ cover2RRLRRRLRR)


private theorem cover2RRLRRRL : Exterior true false true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover2RRLRRRLL) (hr.symm ▸ cover2RRLRRRLR)

public theorem cover2RRLRRRL_checked : Exterior true false true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) := cover2RRLRRRL
private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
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
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (-29 / 48) true))
                  (Tree.witness (25000000 / 5300587) true))))))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-29 / 48) true))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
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
                      (Tree.witness (-29 / 48) true)
                      (Tree.witness (15679283 / 100000000) false)))
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (31 / 128), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (31 / 128), (1 / 4)⟩ : Box) 4 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.split
                          (Tree.split
                            (Tree.split
                              (Tree.witness (15679283 / 100000000) false)
                              (Tree.split
                                (Tree.witness (25000000 / 5300587) true)
                                (Tree.witness (15679283 / 100000000) false)))
                            (Tree.witness (25000000 / 5300587) true))
                          (Tree.witness (15679283 / 100000000) false)))
                      (Tree.witness (15679283 / 100000000) false)))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (15679283 / 100000000) false))))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (15679283 / 100000000) false))))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (25000000 / 5300587) true)
                          (Tree.witness (15679283 / 100000000) false))
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-1638027 / 6250000) true))))
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (15679283 / 100000000) false))))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (25000000 / 5300587) true)))))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (143 / 256), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (143 / 256), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) 4 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) 3 = (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) 3 = (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (143 / 256), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRRLLTree : Tree :=
  (Tree.witness (-29 / 48) true)

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRRLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (71 / 128), (143 / 256), (31 / 128), (63 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (71 / 128), (143 / 256), (31 / 128), (63 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (25000000 / 5300587) true)))
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-29 / 48) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.witness (-8 / 3) true)
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-50000000 / 18699419) true)))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-60607241 / 100000000) true)))))))
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (25000000 / 5300587) true)))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRRLRL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (71 / 128), (143 / 256), (63 / 256), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (71 / 128), (143 / 256), (63 / 256), (1 / 4)⟩ : Box) 1 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-60607241 / 100000000) true))))))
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
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRRLRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (71 / 128), (143 / 256), (63 / 256), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (71 / 128), (143 / 256), (63 / 256), (1 / 4)⟩ : Box) 1 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRRLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (71 / 128), (143 / 256), (63 / 256), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (71 / 128), (143 / 256), (63 / 256), (1 / 4)⟩ : Box) 0 = (⟨(-23 / 128), (-91 / 512), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (71 / 128), (143 / 256), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (71 / 128), (143 / 256), (63 / 256), (1 / 4)⟩ : Box) 0 = (⟨(-91 / 512), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (71 / 128), (143 / 256), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (71 / 128), (143 / 256), (63 / 256), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRRLRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (71 / 128), (143 / 256), (31 / 128), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (71 / 128), (143 / 256), (31 / 128), (1 / 4)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (71 / 128), (143 / 256), (31 / 128), (63 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (71 / 128), (143 / 256), (31 / 128), (1 / 4)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (71 / 128), (143 / 256), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (71 / 128), (143 / 256), (31 / 128), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRRLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRRRLTree : Tree :=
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
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-50000000 / 18699419) true)
                          (Tree.witness (-60607241 / 100000000) true))
                        (Tree.witness (-60607241 / 100000000) true)))
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-50000000 / 18699419) true)
                          (Tree.split
                            (Tree.witness (15679283 / 100000000) false)
                            (Tree.witness (-50000000 / 18699419) true)))
                        (Tree.witness (15679283 / 100000000) false))))
                  (Tree.witness (-50000000 / 18699419) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRRRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (31 / 128), (63 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (31 / 128), (63 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRRRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-8 / 3) true)))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.witness (15679283 / 100000000) false)))))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-8 / 3) true))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-8 / 3) true))
                  (Tree.witness (25000000 / 5300587) true)))))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-29 / 48) true))
                (Tree.witness (-29 / 48) true))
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
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (-60607241 / 100000000) true)))))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRRRRLLLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-101 / 256), (-201 / 512), (129 / 256), (259 / 512), (143 / 256), (287 / 512), (63 / 256), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-101 / 256), (-201 / 512), (129 / 256), (259 / 512), (143 / 256), (287 / 512), (63 / 256), (1 / 4)⟩ : Box) 4 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRRRRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRRRRLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-50000000 / 18699419) true)))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.witness (-50000000 / 18699419) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-8 / 3) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-8 / 3) true))
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-29 / 48) true)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-29 / 48) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (-8 / 3) true))))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (15679283 / 100000000) false)))))))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRRRRLLLRLL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-101 / 256), (-201 / 512), (129 / 256), (259 / 512), (287 / 512), (9 / 16), (63 / 256), (127 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-101 / 256), (-201 / 512), (129 / 256), (259 / 512), (287 / 512), (9 / 16), (63 / 256), (127 / 512)⟩ : Box) 1 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRRRRLLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRRRRLLLRLRTree : Tree :=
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
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRRRRLLLRLR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-101 / 256), (-201 / 512), (129 / 256), (259 / 512), (287 / 512), (9 / 16), (63 / 256), (127 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-101 / 256), (-201 / 512), (129 / 256), (259 / 512), (287 / 512), (9 / 16), (63 / 256), (127 / 512)⟩ : Box) 1 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRRRRLLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRRRRLLLRL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-101 / 256), (-201 / 512), (129 / 256), (259 / 512), (287 / 512), (9 / 16), (63 / 256), (127 / 512)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-101 / 256), (-201 / 512), (129 / 256), (259 / 512), (287 / 512), (9 / 16), (63 / 256), (127 / 512)⟩ : Box) 0 = (⟨(-23 / 128), (-183 / 1024), (-101 / 256), (-201 / 512), (129 / 256), (259 / 512), (287 / 512), (9 / 16), (63 / 256), (127 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-101 / 256), (-201 / 512), (129 / 256), (259 / 512), (287 / 512), (9 / 16), (63 / 256), (127 / 512)⟩ : Box) 0 = (⟨(-183 / 1024), (-91 / 512), (-101 / 256), (-201 / 512), (129 / 256), (259 / 512), (287 / 512), (9 / 16), (63 / 256), (127 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-101 / 256), (-201 / 512), (129 / 256), (259 / 512), (287 / 512), (9 / 16), (63 / 256), (127 / 512)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRRRRLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRRRRLLLRLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRRRRLLLRRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRRRRLLLRR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-101 / 256), (-201 / 512), (129 / 256), (259 / 512), (287 / 512), (9 / 16), (127 / 512), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-101 / 256), (-201 / 512), (129 / 256), (259 / 512), (287 / 512), (9 / 16), (127 / 512), (1 / 4)⟩ : Box) 0 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRRRRLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRRRRLLLR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-101 / 256), (-201 / 512), (129 / 256), (259 / 512), (287 / 512), (9 / 16), (63 / 256), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-101 / 256), (-201 / 512), (129 / 256), (259 / 512), (287 / 512), (9 / 16), (63 / 256), (1 / 4)⟩ : Box) 4 = (⟨(-23 / 128), (-91 / 512), (-101 / 256), (-201 / 512), (129 / 256), (259 / 512), (287 / 512), (9 / 16), (63 / 256), (127 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-101 / 256), (-201 / 512), (129 / 256), (259 / 512), (287 / 512), (9 / 16), (63 / 256), (1 / 4)⟩ : Box) 4 = (⟨(-23 / 128), (-91 / 512), (-101 / 256), (-201 / 512), (129 / 256), (259 / 512), (287 / 512), (9 / 16), (127 / 512), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-101 / 256), (-201 / 512), (129 / 256), (259 / 512), (287 / 512), (9 / 16), (63 / 256), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRRRRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRRRRLLLRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRRRRLLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-101 / 256), (-201 / 512), (129 / 256), (259 / 512), (143 / 256), (9 / 16), (63 / 256), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-101 / 256), (-201 / 512), (129 / 256), (259 / 512), (143 / 256), (9 / 16), (63 / 256), (1 / 4)⟩ : Box) 3 = (⟨(-23 / 128), (-91 / 512), (-101 / 256), (-201 / 512), (129 / 256), (259 / 512), (143 / 256), (287 / 512), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-101 / 256), (-201 / 512), (129 / 256), (259 / 512), (143 / 256), (9 / 16), (63 / 256), (1 / 4)⟩ : Box) 3 = (⟨(-23 / 128), (-91 / 512), (-101 / 256), (-201 / 512), (129 / 256), (259 / 512), (287 / 512), (9 / 16), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-101 / 256), (-201 / 512), (129 / 256), (259 / 512), (143 / 256), (9 / 16), (63 / 256), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRRRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRRRRLLLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-50000000 / 18699419) true)))
        (Tree.witness (-29 / 48) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-50000000 / 18699419) true)))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-29 / 48) true)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true)))))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-8 / 3) true))
            (Tree.witness (-50000000 / 18699419) true)))
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-50000000 / 18699419) true)))
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-50000000 / 18699419) true)))))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRRRRLLR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-101 / 256), (-201 / 512), (259 / 512), (65 / 128), (143 / 256), (9 / 16), (63 / 256), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-101 / 256), (-201 / 512), (259 / 512), (65 / 128), (143 / 256), (9 / 16), (63 / 256), (1 / 4)⟩ : Box) 3 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRRRRLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-101 / 256), (-201 / 512), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (63 / 256), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-101 / 256), (-201 / 512), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (63 / 256), (1 / 4)⟩ : Box) 2 = (⟨(-23 / 128), (-91 / 512), (-101 / 256), (-201 / 512), (129 / 256), (259 / 512), (143 / 256), (9 / 16), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-101 / 256), (-201 / 512), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (63 / 256), (1 / 4)⟩ : Box) 2 = (⟨(-23 / 128), (-91 / 512), (-101 / 256), (-201 / 512), (259 / 512), (65 / 128), (143 / 256), (9 / 16), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-101 / 256), (-201 / 512), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (63 / 256), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRRRRLLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRRRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (25000000 / 5300587) true))))))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-29 / 48) true))
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.witness (25000000 / 5300587) true)))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRRRRLRL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-201 / 512), (-25 / 64), (129 / 256), (259 / 512), (143 / 256), (9 / 16), (63 / 256), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-201 / 512), (-25 / 64), (129 / 256), (259 / 512), (143 / 256), (9 / 16), (63 / 256), (1 / 4)⟩ : Box) 3 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRRRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRRRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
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
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (25000000 / 5300587) true))))
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-50000000 / 18699419) true))
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-29 / 48) true))
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (25000000 / 5300587) true))))
              (Tree.split
                (Tree.witness (-29 / 48) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-60607241 / 100000000) true)))))))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (25000000 / 5300587) true)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (-29 / 48) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true)))))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRRRRLRR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (143 / 256), (9 / 16), (63 / 256), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (143 / 256), (9 / 16), (63 / 256), (1 / 4)⟩ : Box) 3 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRRRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRRRRLR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-201 / 512), (-25 / 64), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (63 / 256), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-201 / 512), (-25 / 64), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (63 / 256), (1 / 4)⟩ : Box) 2 = (⟨(-23 / 128), (-91 / 512), (-201 / 512), (-25 / 64), (129 / 256), (259 / 512), (143 / 256), (9 / 16), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-201 / 512), (-25 / 64), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (63 / 256), (1 / 4)⟩ : Box) 2 = (⟨(-23 / 128), (-91 / 512), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (143 / 256), (9 / 16), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-201 / 512), (-25 / 64), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (63 / 256), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRRRRLRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRRRRL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (63 / 256), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (63 / 256), (1 / 4)⟩ : Box) 1 = (⟨(-23 / 128), (-91 / 512), (-101 / 256), (-201 / 512), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (63 / 256), (1 / 4)⟩ : Box) 1 = (⟨(-23 / 128), (-91 / 512), (-201 / 512), (-25 / 64), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (63 / 256), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRRRRLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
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
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true)))))))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (15679283 / 100000000) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-50000000 / 18699419) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-29 / 48) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-29 / 48) true))))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRRRRRL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-101 / 256), (-201 / 512), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (63 / 256), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-101 / 256), (-201 / 512), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (63 / 256), (1 / 4)⟩ : Box) 2 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (25000000 / 5300587) true))))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (25000000 / 5300587) true))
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
            (Tree.witness (25000000 / 5300587) true)))))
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
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-60607241 / 100000000) true))))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRRRRRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-201 / 512), (-25 / 64), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (63 / 256), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-201 / 512), (-25 / 64), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (63 / 256), (1 / 4)⟩ : Box) 2 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRRRRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (63 / 256), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (63 / 256), (1 / 4)⟩ : Box) 1 = (⟨(-91 / 512), (-45 / 256), (-101 / 256), (-201 / 512), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (63 / 256), (1 / 4)⟩ : Box) 1 = (⟨(-91 / 512), (-45 / 256), (-201 / 512), (-25 / 64), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (63 / 256), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRRRRRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRRRR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (63 / 256), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (63 / 256), (1 / 4)⟩ : Box) 0 = (⟨(-23 / 128), (-91 / 512), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (63 / 256), (1 / 4)⟩ : Box) 0 = (⟨(-91 / 512), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (63 / 256), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRRRRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRRR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (31 / 128), (63 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRRRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) 3 = (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (71 / 128), (143 / 256), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) 3 = (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) 2 = (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) 2 = (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLRR)

public theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLR_checked : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) := cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLR
private def cover5LLRRRRRRRLRLLRRLRLLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (48 / 11) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (32 / 7) true)))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (8 / 5) false)))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-192 / 145) false))
              (Tree.witness (8 / 5) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 145) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-192 / 145) false)
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.split
                (Tree.witness (48 / 11) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-4 / 3) false)
                    (Tree.witness (192 / 43) true))
                  (Tree.split
                    (Tree.witness (-4 / 3) false)
                    (Tree.witness (192 / 121) false))))))
          (Tree.witness (-29 / 96) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (8 / 5) false)
                (Tree.witness (-4 / 3) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-96 / 71) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (8 / 5) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.witness (-96 / 71) false))
                        (Tree.witness (48 / 11) true)))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-48 / 35) false)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.split
                          (Tree.witness (48 / 11) true)
                          (Tree.witness (-96 / 71) false))))
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-4 / 3) false)
                    (Tree.split
                      (Tree.witness (-192 / 143) false)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (64 / 15) true))))
                  (Tree.witness (-64 / 47) false)))))
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLRRLRLLRL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 1 cover5LLRRRRRRRLRLLRRLRLLRLTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLRRLRLLRL_checked : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := cover5LLRRRRRRRLRLLRRLRLLRL
private def cover5LLRRRRRRRLRRLRRLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (-131 / 192) true)
                    (Tree.witness (192 / 41) true))))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (9 / 64) false))
                (Tree.witness (-96 / 73) false))
              (Tree.witness (192 / 41) true))
            (Tree.split
              (Tree.witness (7 / 48) false)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (13 / 96) false)))))
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 43) true)
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (32 / 7) true))))
              (Tree.witness (25000000 / 5300587) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 145) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-4 / 3) false)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.witness (-192 / 145) false))
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.split
          (Tree.witness (-192 / 145) false)
          (Tree.split
            (Tree.witness (-192 / 143) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-4 / 3) false)
                    (Tree.witness (192 / 43) true))
                  (Tree.split
                    (Tree.witness (-4 / 3) false)
                    (Tree.split
                      (Tree.witness (-192 / 143) false)
                      (Tree.split
                        (Tree.witness (-96 / 71) false)
                        (Tree.witness (192 / 43) true)))))
                (Tree.witness (-192 / 145) false))
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.witness (-4 / 3) false)))))))
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (-133 / 192) true)
          (Tree.witness (25000000 / 5300587) true)))))

private theorem cover5LLRRRRRRRLRRLRRLLLLLL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) 1 cover5LLRRRRRRRLRRLRRLLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRRLRRLLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-131 / 192) true))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (48 / 11) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (13 / 96) false)
                (Tree.split
                  (Tree.witness (48 / 11) true)
                  (Tree.witness (1 / 8) false)))
              (Tree.witness (192 / 41) true))
            (Tree.witness (1 / 8) false))))
      (Tree.split
        (Tree.split
          (Tree.witness (-67 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.split
                    (Tree.witness (-127 / 192) true)
                    (Tree.witness (192 / 43) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-133 / 192) true)
                    (Tree.witness (192 / 43) true))
                  (Tree.split
                    (Tree.witness (-133 / 192) true)
                    (Tree.split
                      (Tree.witness (-4 / 3) false)
                      (Tree.witness (-65 / 96) true)))))
              (Tree.witness (192 / 43) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-43 / 64) true)
                  (Tree.split
                    (Tree.witness (-45 / 64) true)
                    (Tree.split
                      (Tree.witness (192 / 43) true)
                      (Tree.witness (-133 / 192) true))))
                (Tree.witness (-133 / 192) true))
              (Tree.witness (-67 / 96) true))))
        (Tree.split
          (Tree.witness (-45 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (13 / 96) false)
                        (Tree.witness (-11 / 16) true))
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.split
                      (Tree.witness (48 / 11) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (25 / 192) false)
                          (Tree.split
                            (Tree.witness (48 / 11) true)
                            (Tree.witness (1 / 8) false)))
                        (Tree.witness (32 / 7) true))))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (13 / 96) false)
                        (Tree.witness (192 / 43) true))
                      (Tree.witness (1 / 8) false))))
                (Tree.witness (-96 / 71) false))
              (Tree.split
                (Tree.witness (48 / 11) true)
                (Tree.witness (-11 / 16) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 8) false)
                (Tree.witness (-67 / 96) true))
              (Tree.witness (-45 / 64) true))))))
    (Tree.split
      (Tree.witness (32 / 7) true)
      (Tree.witness (-67 / 96) true)))

private theorem cover5LLRRRRRRRLRRLRRLLLLLR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) 1 cover5LLRRRRRRRLRRLRRLLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRRLRRLLLLL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) 0 = (⟨(-1 / 4), (-3 / 16), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) 0 = (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRRLRRLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRLLLLLR)

private def cover5LLRRRRRRRLRRLRRLLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192 / 41) true)
      (Tree.split
        (Tree.witness (32 / 7) true)
        (Tree.split
          (Tree.split
            (Tree.witness (8 / 5) false)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 43) true)
                (Tree.split
                  (Tree.witness (48 / 11) true)
                  (Tree.split
                    (Tree.witness (-192 / 143) false)
                    (Tree.witness (64 / 15) true))))
              (Tree.witness (32 / 7) true)))
          (Tree.witness (48 / 11) true))))
    (Tree.witness (25000000 / 5300587) true))

private theorem cover5LLRRRRRRRLRRLRRLLLLRL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 1 cover5LLRRRRRRRLRRLRRLLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRRLRRLLLLRRLLTree : Tree :=
  (Tree.witness (48 / 11) true)

private theorem cover5LLRRRRRRRLRRLRRLLLLRRLL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (1 / 2), (9 / 16), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (1 / 2), (9 / 16), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 3 cover5LLRRRRRRRLRRLRRLLLLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRRLRRLLLLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (48 / 11) true)
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 43) true)
          (Tree.split
            (Tree.witness (48 / 11) true)
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 15) true)
                (Tree.witness (-131 / 192) true))
              (Tree.witness (48 / 11) true))))
        (Tree.witness (32 / 7) true)))
    (Tree.witness (192 / 43) true))

private theorem cover5LLRRRRRRRLRRLRRLLLLRRLRL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (1 / 2)⟩ : Box) 4 cover5LLRRRRRRRLRRLRRLLLLRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRRLRRLLLLRRLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 43) true)
        (Tree.split
          (Tree.split
            (Tree.witness (48 / 11) true)
            (Tree.split
              (Tree.split
                (Tree.witness (25 / 192) false)
                (Tree.split
                  (Tree.witness (48 / 11) true)
                  (Tree.witness (1 / 8) false)))
              (Tree.witness (192 / 43) true)))
          (Tree.witness (48 / 11) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 47) false)
              (Tree.witness (192 / 43) true))
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 11) true)
                (Tree.witness (-96 / 71) false))
              (Tree.witness (192 / 43) true)))
          (Tree.witness (48 / 11) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 47) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-64 / 47) false)
                    (Tree.witness (64 / 15) true))
                  (Tree.split
                    (Tree.witness (1 / 8) false)
                    (Tree.split
                      (Tree.witness (-64 / 47) false)
                      (Tree.witness (1 / 8) false))))
                (Tree.witness (-96 / 71) false))
              (Tree.split
                (Tree.witness (48 / 11) true)
                (Tree.witness (-64 / 47) false))))
          (Tree.split
            (Tree.witness (96 / 23) true)
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 15) true)
                (Tree.split
                  (Tree.witness (64 / 15) true)
                  (Tree.split
                    (Tree.witness (-64 / 47) false)
                    (Tree.witness (64 / 15) true))))
              (Tree.witness (48 / 11) true))))))
    (Tree.witness (192 / 43) true))

private theorem cover5LLRRRRRRRLRRLRRLLLLRRLRRLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-1 / 4), (-3 / 16), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-1 / 4), (-3 / 16), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 1 cover5LLRRRRRRRLRRLRRLLLLRRLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRRLRRLLLLRRLRRLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (64 / 15) true)
    (Tree.split
      (Tree.witness (1 / 8) false)
      (Tree.witness (64 / 15) true)))

private theorem cover5LLRRRRRRRLRRLRRLLLLRRLRRLRLL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (9 / 16), (19 / 32), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (9 / 16), (19 / 32), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRRLRRLLLLRRLRRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRRLRRLLLLRRLRRLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (48 / 11) true)
            (Tree.split
              (Tree.witness (-65 / 96) true)
              (Tree.witness (48 / 11) true)))
          (Tree.split
            (Tree.witness (-2 / 3) true)
            (Tree.split
              (Tree.witness (-133 / 192) true)
              (Tree.split
                (Tree.witness (-48 / 35) false)
                (Tree.witness (-131 / 192) true)))))
        (Tree.witness (48 / 11) true))
      (Tree.witness (-65 / 96) true))
    (Tree.split
      (Tree.witness (64 / 15) true)
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 15) true)
          (Tree.split
            (Tree.witness (64 / 15) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (25 / 192) false)
                    (Tree.witness (-131 / 192) true))
                  (Tree.witness (-131 / 192) true))
                (Tree.witness (-131 / 192) true))
              (Tree.witness (64 / 15) true))))
        (Tree.witness (48 / 11) true))))

private theorem cover5LLRRRRRRRLRRLRRLLLLRRLRRLRLRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (19 / 32), (5 / 8), (13 / 16), (27 / 32), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (19 / 32), (5 / 8), (13 / 16), (27 / 32), (3 / 8), (7 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRRLRRLLLLRRLRRLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRRLRRLLLLRRLRRLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (1 / 8) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-133 / 192) true)
              (Tree.split
                (Tree.witness (-64 / 47) false)
                (Tree.witness (-131 / 192) true)))
            (Tree.witness (23 / 192) false)))
        (Tree.split
          (Tree.witness (64 / 15) true)
          (Tree.witness (-11 / 16) true)))
      (Tree.witness (23 / 192) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 15) true)
            (Tree.split
              (Tree.witness (1 / 8) false)
              (Tree.witness (64 / 15) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (64 / 15) true)
                    (Tree.witness (-64 / 47) false))
                  (Tree.witness (48 / 11) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (1 / 8) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-65 / 96) true)
                        (Tree.witness (64 / 15) true))
                      (Tree.witness (1 / 8) false)))
                  (Tree.witness (64 / 15) true)))
              (Tree.witness (64 / 15) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (1 / 8) false)
                    (Tree.witness (-64 / 47) false))
                  (Tree.witness (96 / 23) true))
                (Tree.witness (1 / 8) false))
              (Tree.split
                (Tree.witness (96 / 23) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (25 / 192) false)
                    (Tree.split
                      (Tree.witness (96 / 23) true)
                      (Tree.witness (1 / 8) false)))
                  (Tree.witness (64 / 15) true))))))
        (Tree.witness (64 / 15) true))
      (Tree.split
        (Tree.split
          (Tree.witness (25 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 8) false)
              (Tree.split
                (Tree.witness (96 / 23) true)
                (Tree.witness (1 / 8) false)))
            (Tree.witness (1 / 8) false)))
        (Tree.witness (96 / 23) true))))

private theorem cover5LLRRRRRRRLRRLRRLLLLRRLRRLRLRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (19 / 32), (5 / 8), (27 / 32), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (19 / 32), (5 / 8), (27 / 32), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRRLRRLLLLRRLRRLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRRLRRLLLLRRLRRLRLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (19 / 32), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (19 / 32), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 3 = (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (19 / 32), (5 / 8), (13 / 16), (27 / 32), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (19 / 32), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 3 = (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (19 / 32), (5 / 8), (27 / 32), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (19 / 32), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRRLRRLLLLRRLRRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRLLLLRRLRRLRLRR)


private theorem cover5LLRRRRRRRLRRLRRLLLLRRLRRLRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 2 = (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (9 / 16), (19 / 32), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 2 = (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (19 / 32), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRRLRRLLLLRRLRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRLLLLRRLRRLRLR)

private def cover5LLRRRRRRRLRRLRRLLLLRRLRRLRRTree : Tree :=
  (Tree.witness (64 / 15) true)

private theorem cover5LLRRRRRRRLRRLRRLLLLRRLRRLRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-7 / 32), (-3 / 16), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-7 / 32), (-3 / 16), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 2 cover5LLRRRRRRRLRRLRRLLLLRRLRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRRLRRLLLLRRLRRLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-3 / 16), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-3 / 16), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 1 = (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-3 / 16), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 1 = (⟨(-5 / 32), (-1 / 8), (-7 / 32), (-3 / 16), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-3 / 16), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRRLRRLLLLRRLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRLLLLRRLRRLRR)


private theorem cover5LLRRRRRRRLRRLRRLLLLRRLRRL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 0 = (⟨(-3 / 16), (-5 / 32), (-1 / 4), (-3 / 16), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 0 = (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-3 / 16), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRRLRRLLLLRRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRLLLLRRLRRLR)

private def cover5LLRRRRRRRLRRLRRLLLLRRLRRRTree : Tree :=
  (Tree.split
    (Tree.witness (64 / 15) true)
    (Tree.split
      (Tree.split
        (Tree.witness (48 / 11) true)
        (Tree.split
          (Tree.witness (64 / 15) true)
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 23) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 15) true)
                  (Tree.split
                    (Tree.witness (96 / 23) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (96 / 23) true)
                        (Tree.witness (1 / 8) false))
                      (Tree.witness (-19 / 64) true))))
                (Tree.witness (48 / 11) true)))
            (Tree.witness (-7 / 24) true))))
      (Tree.witness (192 / 43) true)))

private theorem cover5LLRRRRRRRLRRLRRLLLLRRLRRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 0 cover5LLRRRRRRRLRRLRRLLLLRRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRRLRRLLLLRRLRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 4 = (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 4 = (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRRLRRLLLLRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRLLLLRRLRRR)


private theorem cover5LLRRRRRRRLRRLRRLLLLRRLR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (9 / 16), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (9 / 16), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 3 = (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (9 / 16), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 3 = (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (9 / 16), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRRLRRLLLLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRLLLLRRLRR)


private theorem cover5LLRRRRRRRLRRLRRLLLLRRL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 2 = (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (1 / 2), (9 / 16), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 2 = (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (9 / 16), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRRLRRLLLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRLLLLRRLR)

private def cover5LLRRRRRRRLRRLRRLLLLRRRTree : Tree :=
  (Tree.witness (32 / 7) true)

private theorem cover5LLRRRRRRRLRRLRRLLLLRRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-3 / 16), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-3 / 16), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 2 cover5LLRRRRRRRLRRLRRLLLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRRLRRLLLLRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 1 = (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 1 = (⟨(-3 / 16), (-1 / 8), (-3 / 16), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRRLRRLLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRLLLLRRR)


private theorem cover5LLRRRRRRRLRRLRRLLLLR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 4), (-3 / 16), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 0 = (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRRLRRLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRLLLLRR)


private theorem cover5LLRRRRRRRLRRLRRLLLL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRRLRRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRLLLLR)

private def cover5LLRRRRRRRLRRLRRLLLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-192 / 143) false)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 61) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 143) false)
                  (Tree.witness (192 / 43) true))
                (Tree.split
                  (Tree.witness (13 / 96) false)
                  (Tree.witness (192 / 121) false))))
            (Tree.witness (32 / 7) true))
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (64 / 15) true))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (192 / 43) true))))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (64 / 41) false))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.split
              (Tree.witness (192 / 43) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (25 / 192) false)
                  (Tree.witness (32 / 7) true))
                (Tree.witness (13 / 96) false))))
          (Tree.witness (15679283 / 100000000) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 145) false)
        (Tree.split
          (Tree.witness (-192 / 143) false)
          (Tree.split
            (Tree.witness (-64 / 47) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 71) false)
                  (Tree.witness (192 / 43) true))
                (Tree.split
                  (Tree.witness (25 / 192) false)
                  (Tree.witness (64 / 15) true)))
              (Tree.witness (-4 / 3) false)))))
      (Tree.split
        (Tree.witness (-4 / 3) false)
        (Tree.split
          (Tree.witness (-96 / 71) false)
          (Tree.split
            (Tree.witness (25 / 192) false)
            (Tree.split
              (Tree.witness (25 / 192) false)
              (Tree.witness (-192 / 143) false)))))))

private theorem cover5LLRRRRRRRLRRLRRLLLRLLL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-1 / 4), (-3 / 16), (1 / 2), (5 / 8), (7 / 8), (1), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-1 / 4), (-3 / 16), (1 / 2), (5 / 8), (7 / 8), (1), (1 / 4), (3 / 8)⟩ : Box) 2 cover5LLRRRRRRRLRRLRRLLLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRRLRRLLLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192 / 43) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (25000000 / 5300587) true))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (192 / 43) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 143) false)
          (Tree.witness (-23 / 32) true))
        (Tree.split
          (Tree.witness (192 / 43) true)
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.witness (-96 / 71) false))
            (Tree.witness (25000000 / 5300587) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 143) false)
          (Tree.witness (-23 / 32) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 47) false)
            (Tree.witness (32 / 7) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 11) true)
                (Tree.witness (1 / 8) false))
              (Tree.witness (-96 / 71) false))
            (Tree.witness (48 / 11) true))))))

private theorem cover5LLRRRRRRRLRRLRRLLLRLLR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-3 / 16), (-1 / 8), (1 / 2), (5 / 8), (7 / 8), (1), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-3 / 16), (-1 / 8), (1 / 2), (5 / 8), (7 / 8), (1), (1 / 4), (3 / 8)⟩ : Box) 2 cover5LLRRRRRRRLRRLRRLLLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRRLRRLLLRLL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (7 / 8), (1), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (7 / 8), (1), (1 / 4), (3 / 8)⟩ : Box) 1 = (⟨(-1 / 4), (-3 / 16), (-1 / 4), (-3 / 16), (1 / 2), (5 / 8), (7 / 8), (1), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (7 / 8), (1), (1 / 4), (3 / 8)⟩ : Box) 1 = (⟨(-1 / 4), (-3 / 16), (-3 / 16), (-1 / 8), (1 / 2), (5 / 8), (7 / 8), (1), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (7 / 8), (1), (1 / 4), (3 / 8)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRRLRRLLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRLLLRLLR)

private def cover5LLRRRRRRRLRRLRRLLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (23 / 192) false)
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 8) false)
                (Tree.witness (-96 / 71) false))
              (Tree.split
                (Tree.witness (13 / 96) false)
                (Tree.split
                  (Tree.witness (-11 / 16) true)
                  (Tree.witness (1 / 8) false))))
            (Tree.witness (11 / 96) false)))
        (Tree.witness (15679283 / 100000000) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (32 / 7) true))
        (Tree.witness (23 / 192) false))
      (Tree.split
        (Tree.witness (-133 / 192) true)
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 8) false)
              (Tree.witness (-139 / 192) true))
            (Tree.witness (-35 / 48) true))))))

private theorem cover5LLRRRRRRRLRRLRRLLLRLR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (7 / 8), (1), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (7 / 8), (1), (1 / 4), (3 / 8)⟩ : Box) 1 cover5LLRRRRRRRLRRLRRLLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRRLRRLLLRL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (7 / 8), (1), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (7 / 8), (1), (1 / 4), (3 / 8)⟩ : Box) 0 = (⟨(-1 / 4), (-3 / 16), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (7 / 8), (1), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (7 / 8), (1), (1 / 4), (3 / 8)⟩ : Box) 0 = (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (7 / 8), (1), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (7 / 8), (1), (1 / 4), (3 / 8)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRRLRRLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRLLLRLR)

private def cover5LLRRRRRRRLRRLRRLLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (64 / 15) true)
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 119) false)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (48 / 11) true)))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (8 / 5) false)
                (Tree.witness (-192 / 143) false))
              (Tree.witness (48 / 11) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (64 / 15) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (48 / 11) true)
                          (Tree.witness (-64 / 47) false))
                        (Tree.witness (192 / 43) true)))
                    (Tree.witness (48 / 11) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (64 / 41) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.witness (-96 / 71) false))
                        (Tree.witness (64 / 15) true)))
                    (Tree.witness (8 / 5) false)))
                (Tree.witness (-192 / 139) false))
              (Tree.split
                (Tree.witness (192 / 43) true)
                (Tree.split
                  (Tree.witness (48 / 11) true)
                  (Tree.split
                    (Tree.witness (-64 / 47) false)
                    (Tree.witness (48 / 11) true))))))
          (Tree.witness (8 / 5) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 125) false)
                (Tree.witness (-192 / 143) false))
              (Tree.witness (192 / 125) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-48 / 35) false)
                      (Tree.witness (1 / 8) false))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-49 / 192) true))
                (Tree.witness (-48 / 35) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 15) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (96 / 61) false)
                      (Tree.witness (23 / 192) false))
                    (Tree.witness (64 / 15) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-64 / 47) false)
                    (Tree.witness (96 / 23) true))
                  (Tree.witness (-32 / 23) false)))))
          (Tree.witness (64 / 41) false))))
    (Tree.witness (64 / 15) true))

private theorem cover5LLRRRRRRRLRRLRRLLLRRL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) 1 cover5LLRRRRRRRLRRLRRLLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRRLRRLLLRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 43) true)
            (Tree.split
              (Tree.witness (48 / 11) true)
              (Tree.witness (25 / 192) false)))
          (Tree.witness (32 / 7) true))
        (Tree.witness (1 / 8) false))
      (Tree.witness (64 / 15) true))
    (Tree.split
      (Tree.witness (1 / 8) false)
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (48 / 11) true)))))

private theorem cover5LLRRRRRRRLRRLRRLLLRRRLL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (1 / 2), (9 / 16), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (1 / 2), (9 / 16), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) 3 cover5LLRRRRRRRLRRLRRLLLRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRRLRRLLLRRRLRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 8) false)
                (Tree.witness (48 / 11) true))
              (Tree.witness (1 / 8) false)))
          (Tree.witness (48 / 11) true))
        (Tree.witness (1 / 8) false))
      (Tree.witness (64 / 15) true))
    (Tree.split
      (Tree.witness (1 / 8) false)
      (Tree.split
        (Tree.witness (64 / 41) false)
        (Tree.witness (1 / 8) false))))

private theorem cover5LLRRRRRRRLRRLRRLLLRRRLRLLLLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-1 / 4), (-7 / 32), (9 / 16), (19 / 32), (7 / 8), (15 / 16), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-1 / 4), (-7 / 32), (9 / 16), (19 / 32), (7 / 8), (15 / 16), (3 / 8), (7 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRRLRRLLLRRRLRLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRRLRRLLLRRRLRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-64 / 47) false)
        (Tree.split
          (Tree.witness (13 / 96) false)
          (Tree.split
            (Tree.witness (25 / 192) false)
            (Tree.witness (-96 / 71) false))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 15) true)
              (Tree.split
                (Tree.witness (-48 / 35) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-64 / 47) false))
          (Tree.witness (64 / 15) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 23) true)
                  (Tree.witness (1 / 8) false))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (1 / 8) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 47) false)
                (Tree.split
                  (Tree.witness (-48 / 35) false)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (64 / 15) true))))
              (Tree.split
                (Tree.witness (-64 / 47) false)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-64 / 47) false)))))))
          (Tree.split
            (Tree.witness (48 / 11) true)
            (Tree.split
              (Tree.witness (64 / 15) true)
              (Tree.split
                (Tree.witness (-48 / 35) false)
                (Tree.witness (64 / 15) true)))))))
    (Tree.split
      (Tree.split
        (Tree.witness (-64 / 47) false)
        (Tree.witness (23 / 192) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-64 / 47) false))
          (Tree.split
            (Tree.witness (96 / 23) true)
            (Tree.witness (-64 / 47) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (23 / 192) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (1 / 8) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 15) true)
              (Tree.witness (23 / 192) false))
            (Tree.split
              (Tree.split
                (Tree.witness (25 / 192) false)
                (Tree.witness (96 / 23) true))
              (Tree.witness (25 / 192) false)))))))

private theorem cover5LLRRRRRRRLRRLRRLLLRRRLRLLLLR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-1 / 4), (-7 / 32), (19 / 32), (5 / 8), (7 / 8), (15 / 16), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-1 / 4), (-7 / 32), (19 / 32), (5 / 8), (7 / 8), (15 / 16), (3 / 8), (7 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRRLRRLLLRRRLRLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRRLRRLLLRRRLRLLLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-1 / 4), (-7 / 32), (9 / 16), (5 / 8), (7 / 8), (15 / 16), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-1 / 4), (-7 / 32), (9 / 16), (5 / 8), (7 / 8), (15 / 16), (3 / 8), (7 / 16)⟩ : Box) 2 = (⟨(-3 / 16), (-5 / 32), (-1 / 4), (-7 / 32), (9 / 16), (19 / 32), (7 / 8), (15 / 16), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-1 / 4), (-7 / 32), (9 / 16), (5 / 8), (7 / 8), (15 / 16), (3 / 8), (7 / 16)⟩ : Box) 2 = (⟨(-3 / 16), (-5 / 32), (-1 / 4), (-7 / 32), (19 / 32), (5 / 8), (7 / 8), (15 / 16), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-1 / 4), (-7 / 32), (9 / 16), (5 / 8), (7 / 8), (15 / 16), (3 / 8), (7 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRRLRRLLLRRRLRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRLLLRRRLRLLLLR)

private def cover5LLRRRRRRRLRRLRRLLLRRRLRLLLRTree : Tree :=
  (Tree.split
    (Tree.witness (48 / 11) true)
    (Tree.split
      (Tree.witness (64 / 15) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 139) false)
          (Tree.split
            (Tree.witness (1 / 8) false)
            (Tree.witness (64 / 15) true)))
        (Tree.witness (64 / 15) true))))

private theorem cover5LLRRRRRRRLRRLRRLLLRRRLRLLLR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-7 / 32), (-3 / 16), (9 / 16), (5 / 8), (7 / 8), (15 / 16), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-7 / 32), (-3 / 16), (9 / 16), (5 / 8), (7 / 8), (15 / 16), (3 / 8), (7 / 16)⟩ : Box) 2 cover5LLRRRRRRRLRRLRRLLLRRRLRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRRLRRLLLRRRLRLLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-1 / 4), (-3 / 16), (9 / 16), (5 / 8), (7 / 8), (15 / 16), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-1 / 4), (-3 / 16), (9 / 16), (5 / 8), (7 / 8), (15 / 16), (3 / 8), (7 / 16)⟩ : Box) 1 = (⟨(-3 / 16), (-5 / 32), (-1 / 4), (-7 / 32), (9 / 16), (5 / 8), (7 / 8), (15 / 16), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-1 / 4), (-3 / 16), (9 / 16), (5 / 8), (7 / 8), (15 / 16), (3 / 8), (7 / 16)⟩ : Box) 1 = (⟨(-3 / 16), (-5 / 32), (-7 / 32), (-3 / 16), (9 / 16), (5 / 8), (7 / 8), (15 / 16), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-1 / 4), (-3 / 16), (9 / 16), (5 / 8), (7 / 8), (15 / 16), (3 / 8), (7 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRRLRRLLLRRRLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRLLLRRRLRLLLR)

private def cover5LLRRRRRRRLRRLRRLLLRRRLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (1 / 8) false)
      (Tree.split
        (Tree.split
          (Tree.witness (23 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 8) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (1 / 8) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-53 / 192) true)
                        (Tree.witness (96 / 23) true))
                      (Tree.witness (1 / 8) false)))
                  (Tree.witness (1 / 8) false)))
              (Tree.split
                (Tree.witness (64 / 15) true)
                (Tree.split
                  (Tree.witness (96 / 23) true)
                  (Tree.split
                    (Tree.witness (23 / 192) false)
                    (Tree.witness (96 / 23) true)))))
            (Tree.witness (23 / 192) false)))
        (Tree.witness (23 / 192) false)))
    (Tree.split
      (Tree.split
        (Tree.witness (48 / 11) true)
        (Tree.witness (23 / 192) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-11 / 16) true)
          (Tree.witness (64 / 15) true))
        (Tree.split
          (Tree.witness (11 / 96) false)
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 8) false)
              (Tree.witness (48 / 11) true))
            (Tree.witness (11 / 96) false))))))

private theorem cover5LLRRRRRRRLRRLRRLLLRRRLRLLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-3 / 16), (9 / 16), (5 / 8), (7 / 8), (15 / 16), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-3 / 16), (9 / 16), (5 / 8), (7 / 8), (15 / 16), (3 / 8), (7 / 16)⟩ : Box) 1 cover5LLRRRRRRRLRRLRRLLLRRRLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRRLRRLLLRRRLRLL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (9 / 16), (5 / 8), (7 / 8), (15 / 16), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (9 / 16), (5 / 8), (7 / 8), (15 / 16), (3 / 8), (7 / 16)⟩ : Box) 0 = (⟨(-3 / 16), (-5 / 32), (-1 / 4), (-3 / 16), (9 / 16), (5 / 8), (7 / 8), (15 / 16), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (9 / 16), (5 / 8), (7 / 8), (15 / 16), (3 / 8), (7 / 16)⟩ : Box) 0 = (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-3 / 16), (9 / 16), (5 / 8), (7 / 8), (15 / 16), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (9 / 16), (5 / 8), (7 / 8), (15 / 16), (3 / 8), (7 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRRLRRLLLRRRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRLLLRRRLRLLR)

private def cover5LLRRRRRRRLRRLRRLLLRRRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (64 / 41) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (96 / 23) true)))
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.witness (48 / 11) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (96 / 23) true)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-55 / 192) true)
                (Tree.witness (64 / 15) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (1 / 8) false)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.witness (-9 / 32) true)))
                (Tree.witness (96 / 23) true)))
            (Tree.witness (-19 / 64) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (96 / 23) true)
                    (Tree.split
                      (Tree.witness (23 / 192) false)
                      (Tree.witness (-1638027 / 6250000) true)))))
              (Tree.witness (23 / 192) false))
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.witness (96 / 23) true)))

private theorem cover5LLRRRRRRRLRRLRRLLLRRRLRLR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (9 / 16), (5 / 8), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (9 / 16), (5 / 8), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) 0 cover5LLRRRRRRRLRRLRRLLLRRRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRRLRRLLLRRRLRL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (9 / 16), (5 / 8), (7 / 8), (15 / 16), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (9 / 16), (5 / 8), (7 / 8), (15 / 16), (3 / 8), (1 / 2)⟩ : Box) 4 = (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (9 / 16), (5 / 8), (7 / 8), (15 / 16), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (9 / 16), (5 / 8), (7 / 8), (15 / 16), (3 / 8), (1 / 2)⟩ : Box) 4 = (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (9 / 16), (5 / 8), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (9 / 16), (5 / 8), (7 / 8), (15 / 16), (3 / 8), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRRLRRLLLRRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRLLLRRRLRLR)

private def cover5LLRRRRRRRLRRLRRLLLRRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (1 / 8) false)
          (Tree.split
            (Tree.split
              (Tree.witness (23 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (23 / 192) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.witness (-64 / 47) false)))
                (Tree.witness (23 / 192) false)))
            (Tree.witness (23 / 192) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (23 / 192) false)
              (Tree.witness (64 / 15) true))
            (Tree.witness (23 / 192) false))
          (Tree.split
            (Tree.split
              (Tree.witness (25 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (64 / 15) true)
                    (Tree.witness (-48 / 35) false))
                  (Tree.witness (48 / 11) true))
                (Tree.split
                  (Tree.witness (1 / 8) false)
                  (Tree.witness (64 / 15) true))))
            (Tree.split
              (Tree.witness (11 / 96) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (1 / 8) false)
                  (Tree.witness (96 / 23) true))
                (Tree.witness (11 / 96) false))))))
      (Tree.witness (11 / 96) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.witness (32 / 21) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (23 / 192) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.split
          (Tree.witness (192 / 47) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 47) true)
                (Tree.witness (11 / 96) false))
              (Tree.witness (96 / 23) true))
            (Tree.split
              (Tree.witness (11 / 96) false)
              (Tree.witness (32 / 21) false)))))))

private theorem cover5LLRRRRRRRLRRLRRLLLRRRLRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (9 / 16), (5 / 8), (15 / 16), (1), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (9 / 16), (5 / 8), (15 / 16), (1), (3 / 8), (1 / 2)⟩ : Box) 4 cover5LLRRRRRRRLRRLRRLLLRRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRRLRRLLLRRRLR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (9 / 16), (5 / 8), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (9 / 16), (5 / 8), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) 3 = (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (9 / 16), (5 / 8), (7 / 8), (15 / 16), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (9 / 16), (5 / 8), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) 3 = (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (9 / 16), (5 / 8), (15 / 16), (1), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (9 / 16), (5 / 8), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRRLRRLLLRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRLLLRRRLRR)


private theorem cover5LLRRRRRRRLRRLRRLLLRRRL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (1 / 2), (5 / 8), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (1 / 2), (5 / 8), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) 2 = (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (1 / 2), (9 / 16), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (1 / 2), (5 / 8), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) 2 = (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (9 / 16), (5 / 8), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (1 / 2), (5 / 8), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRRLRRLLLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRLLLRRRLR)

private def cover5LLRRRRRRRLRRLRRLLLRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (192 / 43) true)
    (Tree.split
      (Tree.witness (48 / 11) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 11) true)
              (Tree.split
                (Tree.witness (48 / 11) true)
                (Tree.split
                  (Tree.witness (1 / 8) false)
                  (Tree.witness (64 / 15) true))))
            (Tree.witness (192 / 43) true))
          (Tree.split
            (Tree.split
              (Tree.witness (11 / 96) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-23 / 32) true)
                  (Tree.witness (64 / 15) true))
                (Tree.witness (7 / 64) false)))
            (Tree.witness (48 / 11) true)))
        (Tree.witness (64 / 15) true))))

private theorem cover5LLRRRRRRRLRRLRRLLLRRRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-3 / 16), (-1 / 8), (1 / 2), (5 / 8), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-3 / 16), (-1 / 8), (1 / 2), (5 / 8), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) 2 cover5LLRRRRRRRLRRLRRLLLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRRLRRLLLRRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) 1 = (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (1 / 2), (5 / 8), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) 1 = (⟨(-3 / 16), (-1 / 8), (-3 / 16), (-1 / 8), (1 / 2), (5 / 8), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRRLRRLLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRLLLRRRR)


private theorem cover5LLRRRRRRRLRRLRRLLLRR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 4), (-3 / 16), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) 0 = (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRRLRRLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRLLLRRR)


private theorem cover5LLRRRRRRRLRRLRRLLLR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (7 / 8), (1), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (7 / 8), (1), (1 / 4), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (7 / 8), (1), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (7 / 8), (1), (1 / 4), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (7 / 8), (1), (1 / 4), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRRLRRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRLLLRR)


private theorem cover5LLRRRRRRRLRRLRRLLL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (7 / 8), (1), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRRLRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRLLLR)

public theorem cover5LLRRRRRRRLRRLRRLLL_checked : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) := cover5LLRRRRRRRLRRLRRLLL

end CFM.Six.PhaseCover
