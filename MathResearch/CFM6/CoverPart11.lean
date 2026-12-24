module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover0RLRLLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-3 / 64) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-5 / 192) false)
                  (Tree.split
                    (Tree.witness (-1 / 192) false)
                    (Tree.witness (35 / 64) false)))
                (Tree.witness (-5 / 192) false))
              (Tree.witness (-1 / 48) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-71 / 192) true)
                (Tree.witness (-1 / 32) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-3 / 64) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-5 / 192) false)
                      (Tree.split
                        (Tree.witness (-37 / 96) true)
                        (Tree.witness (-5 / 192) false)))
                    (Tree.split
                      (Tree.witness (-1 / 32) false)
                      (Tree.split
                        (Tree.witness (-77 / 192) true)
                        (Tree.witness (-1 / 24) false)))))
                (Tree.witness (-3 / 64) false))))
          (Tree.split
            (Tree.split
              (Tree.witness (53 / 96) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-3 / 64) false)
                  (Tree.witness (192 / 169) true))
                (Tree.witness (-3 / 64) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (-77 / 192) true)
                (Tree.witness (-1 / 24) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-25 / 64) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-7 / 192) false)
                      (Tree.witness (-19 / 48) true))
                    (Tree.witness (1 / 2) false)))
                (Tree.witness (-11 / 192) false))))))
      (Tree.witness (-1 / 24) false))
    (Tree.witness (-5 / 192) false))

private theorem cover0RLRLLRRLLL : Exterior true true true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true true true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 0 cover0RLRLLRRLLLTree (by decide +kernel)

private def cover0RLRLLRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-29 / 64) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-27 / 64) true)
            (Tree.split
              (Tree.witness (-77 / 192) true)
              (Tree.split
                (Tree.witness (-27 / 64) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-5 / 96) false)
                    (Tree.witness (-41 / 96) true))
                  (Tree.witness (-13 / 32) true)))))
          (Tree.witness (-29 / 64) true))
        (Tree.witness (-83 / 192) true)))
    (Tree.split
      (Tree.witness (-3 / 32) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-19 / 48) true)
              (Tree.witness (-7 / 96) false))
            (Tree.witness (-7 / 96) false))
          (Tree.split
            (Tree.witness (-89 / 192) true)
            (Tree.split
              (Tree.witness (-29 / 64) true)
              (Tree.split
                (Tree.witness (-91 / 192) true)
                (Tree.split
                  (Tree.witness (-192 / 167) true)
                  (Tree.witness (-29 / 64) true))))))
        (Tree.split
          (Tree.witness (-7 / 96) false)
          (Tree.witness (-47 / 96) true)))))

private theorem cover0RLRLLRRLLRL : Exterior true true true (⟨(1 / 2), (3 / 4), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true true true (⟨(1 / 2), (3 / 4), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 1 cover0RLRLLRRLLRLTree (by decide +kernel)

private def cover0RLRLLRRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1 / 12) false)
          (Tree.witness (-15 / 32) true))
        (Tree.witness (-43 / 96) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-25 / 64) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-96 / 89) true)
                    (Tree.witness (-25 / 64) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-77 / 192) true)
                      (Tree.witness (-3 / 64) false))
                    (Tree.witness (-5 / 12) true))))
              (Tree.witness (-11 / 192) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-7 / 96) false)
                (Tree.witness (192 / 61) false))
              (Tree.witness (-7 / 96) false)))
          (Tree.split
            (Tree.witness (-41 / 96) true)
            (Tree.split
              (Tree.witness (64 / 15) false)
              (Tree.split
                (Tree.witness (-85 / 192) true)
                (Tree.witness (96 / 29) false)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-19 / 48) true)
              (Tree.witness (-5 / 64) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-17 / 192) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-13 / 192) false)
                    (Tree.split
                      (Tree.witness (-27 / 64) true)
                      (Tree.witness (-13 / 192) false)))
                  (Tree.witness (-7 / 96) false)))
              (Tree.witness (-1 / 12) false)))
          (Tree.witness (-85 / 192) true))))
    (Tree.split
      (Tree.witness (-7 / 64) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-1 / 12) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-89 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1 / 12) false)
                    (Tree.witness (-89 / 192) true))
                  (Tree.witness (-85 / 192) true)))
              (Tree.witness (-5 / 48) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-11 / 96) false)
                (Tree.split
                  (Tree.witness (-192 / 167) true)
                  (Tree.witness (-5 / 48) false)))
              (Tree.witness (-11 / 96) false))))
        (Tree.witness (-3 / 32) false))))

private theorem cover0RLRLLRRLLRR : Exterior true true true (⟨(3 / 4), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true true true (⟨(3 / 4), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 1 cover0RLRLLRRLLRRTree (by decide +kernel)


private theorem cover0RLRLLRRLLR : Exterior true true true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 0 = (⟨(1 / 2), (3 / 4), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 0 = (⟨(3 / 4), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 0 (hl.symm ▸ cover0RLRLLRRLLRL) (hr.symm ▸ cover0RLRLLRRLLRR)


private theorem cover0RLRLLRRLL : Exterior true true true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover0RLRLLRRLLL) (hr.symm ▸ cover0RLRLLRRLLR)

private def cover0RLRLLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-43 / 96) true)
              (Tree.witness (-11 / 192) false))
            (Tree.witness (-15 / 32) true))
          (Tree.witness (13 / 24) false))
        (Tree.witness (17 / 32) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-17 / 192) false)
          (Tree.witness (-13 / 24) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (103 / 192) false)
              (Tree.witness (-5 / 96) false))
            (Tree.witness (-5 / 96) false))
          (Tree.witness (17 / 32) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-7 / 96) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (103 / 192) false)
                (Tree.split
                  (Tree.witness (-103 / 192) true)
                  (Tree.witness (13 / 24) false)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-1 / 12) false)
                  (Tree.witness (17 / 32) false))
                (Tree.witness (-5 / 64) false)))
            (Tree.split
              (Tree.witness (-31 / 64) true)
              (Tree.witness (-5 / 64) false))))
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 27) false)
            (Tree.split
              (Tree.split
                (Tree.witness (49 / 96) false)
                (Tree.witness (-13 / 192) false))
              (Tree.split
                (Tree.witness (32 / 31) true)
                (Tree.witness (-5 / 64) false))))
          (Tree.witness (187 / 192) true)))
      (Tree.split
        (Tree.witness (-19 / 192) false)
        (Tree.split
          (Tree.witness (-13 / 192) false)
          (Tree.split
            (Tree.witness (192 / 91) false)
            (Tree.split
              (Tree.split
                (Tree.witness (25 / 48) false)
                (Tree.witness (-19 / 192) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-11 / 96) false)
                  (Tree.witness (23 / 24) true))
                (Tree.witness (-11 / 96) false))))))))

private theorem cover0RLRLLRRLRL : Exterior true true true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true true true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 cover0RLRLLRRLRLTree (by decide +kernel)

private def cover0RLRLLRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-89 / 192) true)
      (Tree.split
        (Tree.witness (-13 / 24) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-17 / 192) false)
            (Tree.witness (-103 / 192) true))
          (Tree.witness (-17 / 32) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (-31 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-7 / 16) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-85 / 192) true)
                  (Tree.split
                    (Tree.witness (-5 / 64) false)
                    (Tree.witness (15 / 32) false)))
                (Tree.witness (-19 / 192) false)))
            (Tree.witness (-31 / 64) true))
          (Tree.split
            (Tree.split
              (Tree.witness (91 / 192) false)
              (Tree.split
                (Tree.witness (89 / 192) false)
                (Tree.split
                  (Tree.witness (-97 / 192) true)
                  (Tree.witness (91 / 192) false))))
            (Tree.witness (-101 / 192) true))))
      (Tree.witness (-7 / 64) false)))

private theorem cover0RLRLLRRLRR : Exterior true true true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound true true true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 cover0RLRLLRRLRRTree (by decide +kernel)


private theorem cover0RLRLLRRLR : Exterior true true true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover0RLRLLRRLRL) (hr.symm ▸ cover0RLRLLRRLRR)


private theorem cover0RLRLLRRL : Exterior true true true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover0RLRLLRRLL) (hr.symm ▸ cover0RLRLLRRLR)

private def cover0RLRLLRRRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.split
                (Tree.witness (48 / 19) false)
                (Tree.split
                  (Tree.witness (-23 / 64) true)
                  (Tree.witness (-64 / 63) true))))
            (Tree.witness (-1) true))
          (Tree.witness (-1) true))
        (Tree.witness (-1) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-11 / 32) true)
          (Tree.witness (-16 / 15) true))
        (Tree.witness (-192 / 181) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (13 / 24) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 19) false)
                (Tree.split
                  (Tree.witness (101 / 192) false)
                  (Tree.witness (-5 / 192) false)))
              (Tree.witness (101 / 192) false))
            (Tree.witness (192 / 79) false)))
        (Tree.witness (64 / 25) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-3 / 8) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-37 / 96) true)
                  (Tree.witness (-1 / 32) false))
                (Tree.witness (-13 / 32) true))
              (Tree.witness (1 / 2) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-24 / 23) true)
                (Tree.witness (-25 / 64) true))
              (Tree.witness (97 / 192) false))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 29) true)
                (Tree.split
                  (Tree.witness (-19 / 48) true)
                  (Tree.split
                    (Tree.witness (-3 / 8) true)
                    (Tree.split
                      (Tree.witness (-3 / 8) true)
                      (Tree.witness (-192 / 181) true)))))
              (Tree.witness (95 / 192) false))
            (Tree.witness (192 / 185) true))
          (Tree.split
            (Tree.witness (-7 / 192) false)
            (Tree.split
              (Tree.witness (-48 / 47) true)
              (Tree.split
                (Tree.witness (47 / 48) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-25 / 64) true)
                    (Tree.split
                      (Tree.witness (-5 / 96) false)
                      (Tree.witness (-24 / 23) true)))
                  (Tree.witness (12 / 5) false)))))))))

private theorem cover0RLRLLRRRLLLLL : Exterior true true true (⟨(1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true true true (⟨(1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 3 cover0RLRLLRRRLLLLLTree (by decide +kernel)

private def cover0RLRLLRRRLLLLRTree : Tree :=
  (Tree.split
    (Tree.witness (-48 / 47) true)
    (Tree.split
      (Tree.witness (192 / 77) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-3 / 8) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-32 / 31) true)
              (Tree.split
                (Tree.witness (191 / 192) true)
                (Tree.witness (-77 / 192) true)))
            (Tree.split
              (Tree.witness (-64 / 63) true)
              (Tree.split
                (Tree.witness (187 / 192) true)
                (Tree.witness (-77 / 192) true)))))
        (Tree.split
          (Tree.witness (187 / 192) true)
          (Tree.witness (-16 / 15) true)))))

private theorem cover0RLRLLRRRLLLLR : Exterior true true true (⟨(1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true true true (⟨(1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 3 cover0RLRLLRRRLLLLRTree (by decide +kernel)


private theorem cover0RLRLLRRRLLLL : Exterior true true true (⟨(1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 2 = (⟨(1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 2 = (⟨(1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 2 (hl.symm ▸ cover0RLRLLRRRLLLLL) (hr.symm ▸ cover0RLRLLRRRLLLLR)

private def cover0RLRLLRRRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1 / 32) false)
              (Tree.witness (-1) true))
            (Tree.witness (-1) true))
          (Tree.witness (-1) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-3 / 64) false)
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (101 / 192) false)
                    (Tree.witness (-1) true))
                  (Tree.split
                    (Tree.witness (-19 / 48) true)
                    (Tree.witness (-3 / 64) false)))))
            (Tree.witness (-1) true))
          (Tree.witness (-3 / 64) false))))
    (Tree.witness (-32 / 31) true))

private theorem cover0RLRLLRRRLLLR : Exterior true true true (⟨(1 / 2), (3 / 4), (-1 / 4), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true true true (⟨(1 / 2), (3 / 4), (-1 / 4), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 2 cover0RLRLLRRRLLLRTree (by decide +kernel)


private theorem cover0RLRLLRRRLLL : Exterior true true true (⟨(1 / 2), (3 / 4), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (3 / 4), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (3 / 4), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(1 / 2), (3 / 4), (-1 / 4), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(1 / 2), (3 / 4), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 1 (hl.symm ▸ cover0RLRLLRRRLLLL) (hr.symm ▸ cover0RLRLLRRRLLLR)

private def cover0RLRLLRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 187) true)
        (Tree.split
          (Tree.witness (96 / 35) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (95 / 96) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (191 / 192) true)
                        (Tree.witness (-1 / 24) false))
                      (Tree.witness (48 / 17) false)))
                  (Tree.witness (185 / 192) true))
                (Tree.witness (47 / 48) true))
              (Tree.split
                (Tree.witness (-5 / 96) false)
                (Tree.witness (32 / 13) false)))
            (Tree.witness (192 / 71) false))))
      (Tree.split
        (Tree.witness (-1) true)
        (Tree.witness (64 / 25) false)))
    (Tree.witness (-5 / 192) false))

private theorem cover0RLRLLRRRLLR : Exterior true true true (⟨(3 / 4), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true true true (⟨(3 / 4), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 1 cover0RLRLLRRRLLRTree (by decide +kernel)


private theorem cover0RLRLLRRRLL : Exterior true true true (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(1 / 2), (3 / 4), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(3 / 4), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 0 (hl.symm ▸ cover0RLRLLRRRLLL) (hr.symm ▸ cover0RLRLLRRRLLR)

private def cover0RLRLLRRRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-19 / 48) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-3 / 8) true)
              (Tree.witness (-35 / 96) true))
            (Tree.witness (-48 / 43) true)))
        (Tree.witness (-5 / 12) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-41 / 96) true)
          (Tree.split
            (Tree.witness (-77 / 192) true)
            (Tree.split
              (Tree.witness (-77 / 192) true)
              (Tree.split
                (Tree.witness (-64 / 57) true)
                (Tree.witness (-13 / 32) true)))))
        (Tree.witness (-29 / 64) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-12 / 11) true)
        (Tree.witness (-13 / 32) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-5 / 12) true)
          (Tree.split
            (Tree.witness (-19 / 48) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 179) true)
                (Tree.witness (-19 / 48) true))
              (Tree.witness (-192 / 173) true))))
        (Tree.witness (-7 / 16) true))))

private theorem cover0RLRLLRRRLRLL : Exterior true true true (⟨(1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true true true (⟨(1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 2 cover0RLRLLRRRLRLLTree (by decide +kernel)

private def cover0RLRLLRRRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-32 / 29) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-7 / 16) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-32 / 29) true)
                (Tree.witness (-11 / 24) true))
              (Tree.witness (-192 / 175) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 85) true)
                (Tree.witness (-43 / 96) true))
              (Tree.witness (-64 / 57) true))
            (Tree.witness (-192 / 173) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-77 / 192) true)
            (Tree.split
              (Tree.witness (-7 / 96) false)
              (Tree.split
                (Tree.witness (-48 / 47) true)
                (Tree.split
                  (Tree.witness (-13 / 192) false)
                  (Tree.witness (-85 / 192) true)))))
          (Tree.split
            (Tree.split
              (Tree.witness (-7 / 96) false)
              (Tree.split
                (Tree.witness (-96 / 91) true)
                (Tree.split
                  (Tree.witness (-1 / 16) false)
                  (Tree.witness (-83 / 192) true))))
            (Tree.witness (-7 / 96) false)))
        (Tree.split
          (Tree.witness (-11 / 24) true)
          (Tree.split
            (Tree.witness (-29 / 64) true)
            (Tree.split
              (Tree.witness (-43 / 96) true)
              (Tree.split
                (Tree.witness (-48 / 43) true)
                (Tree.witness (-29 / 64) true)))))))
    (Tree.split
      (Tree.witness (-64 / 57) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-25 / 64) true)
            (Tree.witness (-64 / 61) true))
          (Tree.witness (-64 / 59) true))
        (Tree.split
          (Tree.witness (-7 / 16) true)
          (Tree.split
            (Tree.witness (-83 / 192) true)
            (Tree.witness (-8 / 7) true))))))

private theorem cover0RLRLLRRRLRLR : Exterior true true true (⟨(1 / 2), (3 / 4), (-1 / 4), (0), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true true true (⟨(1 / 2), (3 / 4), (-1 / 4), (0), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 2 cover0RLRLLRRRLRLRTree (by decide +kernel)


private theorem cover0RLRLLRRRLRL : Exterior true true true (⟨(1 / 2), (3 / 4), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (3 / 4), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 1 = (⟨(1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (3 / 4), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 1 = (⟨(1 / 2), (3 / 4), (-1 / 4), (0), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(1 / 2), (3 / 4), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 1 (hl.symm ▸ cover0RLRLLRRRLRLL) (hr.symm ▸ cover0RLRLLRRRLRLR)

private def cover0RLRLLRRRLRRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-192 / 173) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-77 / 192) true)
          (Tree.witness (-96 / 83) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-8 / 7) true)
            (Tree.witness (-41 / 96) true))
          (Tree.witness (-192 / 169) true)))
      (Tree.witness (-96 / 79) true)))

private theorem cover0RLRLLRRRLRRLLL : Exterior true true true (⟨(3 / 4), (1), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (-1), (-3 / 4), (-1 / 2), (0)⟩ : Box) :=
  check_sound true true true (⟨(3 / 4), (1), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (-1), (-3 / 4), (-1 / 2), (0)⟩ : Box) 4 cover0RLRLLRRRLRRLLLTree (by decide +kernel)

private def cover0RLRLLRRRLRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-25 / 64) true)
                (Tree.split
                  (Tree.witness (192 / 67) false)
                  (Tree.split
                    (Tree.witness (-1 / 16) false)
                    (Tree.witness (-192 / 179) true))))
              (Tree.witness (-5 / 12) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-79 / 192) true)
                (Tree.split
                  (Tree.witness (23 / 48) false)
                  (Tree.witness (-11 / 192) false)))
              (Tree.witness (-83 / 192) true)))
          (Tree.split
            (Tree.witness (-48 / 43) true)
            (Tree.split
              (Tree.witness (23 / 24) true)
              (Tree.witness (-5 / 12) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1 / 16) false)
              (Tree.split
                (Tree.witness (-41 / 96) true)
                (Tree.witness (-11 / 192) false)))
            (Tree.split
              (Tree.witness (-13 / 192) false)
              (Tree.witness (-7 / 16) true)))
          (Tree.split
            (Tree.witness (-96 / 89) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-5 / 96) false)
                    (Tree.witness (187 / 192) true))
                  (Tree.witness (-1 / 16) false))
                (Tree.witness (-48 / 43) true))
              (Tree.split
                (Tree.witness (-83 / 192) true)
                (Tree.split
                  (Tree.witness (-5 / 12) true)
                  (Tree.witness (-1 / 16) false)))))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 65) false)
            (Tree.split
              (Tree.witness (64 / 23) false)
              (Tree.split
                (Tree.witness (-5 / 12) true)
                (Tree.witness (192 / 65) false))))
          (Tree.witness (64 / 23) false))
        (Tree.split
          (Tree.witness (-13 / 192) false)
          (Tree.witness (-192 / 167) true))))
    (Tree.split
      (Tree.witness (-83 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-5 / 12) true)
          (Tree.witness (48 / 17) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-7 / 16) true)
                (Tree.witness (-192 / 161) true))
              (Tree.witness (-11 / 24) true))
            (Tree.witness (-43 / 96) true))
          (Tree.split
            (Tree.witness (-48 / 41) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-85 / 192) true)
                (Tree.witness (-192 / 161) true))
              (Tree.witness (-89 / 192) true)))))))

private theorem cover0RLRLLRRRLRRLLR : Exterior true true true (⟨(3 / 4), (1), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true true true (⟨(3 / 4), (1), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0)⟩ : Box) 4 cover0RLRLLRRRLRRLLRTree (by decide +kernel)


private theorem cover0RLRLLRRRLRRLL : Exterior true true true (⟨(3 / 4), (1), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(3 / 4), (1), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 3 = (⟨(3 / 4), (1), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (-1), (-3 / 4), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(3 / 4), (1), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 3 = (⟨(3 / 4), (1), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(3 / 4), (1), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 3 (hl.symm ▸ cover0RLRLLRRRLRRLLL) (hr.symm ▸ cover0RLRLLRRRLRRLLR)

private def cover0RLRLLRRRLRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-64 / 57) true)
    (Tree.split
      (Tree.witness (-192 / 167) true)
      (Tree.split
        (Tree.witness (-79 / 192) true)
        (Tree.witness (-64 / 53) true))))

private theorem cover0RLRLLRRRLRRLR : Exterior true true true (⟨(3 / 4), (1), (-1 / 2), (-1 / 4), (3 / 4), (1), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true true true (⟨(3 / 4), (1), (-1 / 2), (-1 / 4), (3 / 4), (1), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 3 cover0RLRLLRRRLRRLRTree (by decide +kernel)


private theorem cover0RLRLLRRRLRRL : Exterior true true true (⟨(3 / 4), (1), (-1 / 2), (-1 / 4), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(3 / 4), (1), (-1 / 2), (-1 / 4), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 2 = (⟨(3 / 4), (1), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(3 / 4), (1), (-1 / 2), (-1 / 4), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 2 = (⟨(3 / 4), (1), (-1 / 2), (-1 / 4), (3 / 4), (1), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(3 / 4), (1), (-1 / 2), (-1 / 4), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 2 (hl.symm ▸ cover0RLRLLRRRLRRLL) (hr.symm ▸ cover0RLRLLRRRLRRLR)

private def cover0RLRLLRRRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-192 / 167) true)
      (Tree.split
        (Tree.witness (-13 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-7 / 16) true)
              (Tree.split
                (Tree.witness (-192 / 167) true)
                (Tree.witness (-85 / 192) true)))
            (Tree.split
              (Tree.witness (-7 / 64) false)
              (Tree.witness (-96 / 83) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-19 / 192) false)
                  (Tree.witness (-43 / 96) true))
                (Tree.witness (-7 / 64) false))
              (Tree.witness (-16 / 13) true))
            (Tree.witness (-3 / 32) false)))))
    (Tree.witness (-48 / 41) true))

private theorem cover0RLRLLRRRLRRR : Exterior true true true (⟨(3 / 4), (1), (-1 / 4), (0), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true true true (⟨(3 / 4), (1), (-1 / 4), (0), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 2 cover0RLRLLRRRLRRRTree (by decide +kernel)


private theorem cover0RLRLLRRRLRR : Exterior true true true (⟨(3 / 4), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(3 / 4), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 1 = (⟨(3 / 4), (1), (-1 / 2), (-1 / 4), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(3 / 4), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 1 = (⟨(3 / 4), (1), (-1 / 4), (0), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(3 / 4), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 1 (hl.symm ▸ cover0RLRLLRRRLRRL) (hr.symm ▸ cover0RLRLLRRRLRRR)


private theorem cover0RLRLLRRRLR : Exterior true true true (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 0 = (⟨(1 / 2), (3 / 4), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 0 = (⟨(3 / 4), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 0 (hl.symm ▸ cover0RLRLLRRRLRL) (hr.symm ▸ cover0RLRLLRRRLRR)


private theorem cover0RLRLLRRRL : Exterior true true true (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover0RLRLLRRRLL) (hr.symm ▸ cover0RLRLLRRRLR)

private def cover0RLRLLRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (63 / 64) true)
            (Tree.witness (97 / 192) false))
          (Tree.witness (23 / 48) false))
        (Tree.witness (61 / 64) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 83) false)
                (Tree.witness (-11 / 12) true))
              (Tree.witness (96 / 41) false))
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 2) false)
                (Tree.split
                  (Tree.witness (25 / 48) false)
                  (Tree.split
                    (Tree.witness (-1 / 24) false)
                    (Tree.witness (47 / 96) false))))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1 / 16) false)
                    (Tree.witness (95 / 192) false))
                  (Tree.witness (192 / 89) false))
                (Tree.witness (-5 / 96) false))))
          (Tree.split
            (Tree.witness (24 / 11) false)
            (Tree.witness (95 / 192) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 41) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (96 / 41) false)
                      (Tree.witness (1 / 2) false))
                    (Tree.witness (91 / 192) false))
                  (Tree.witness (64 / 29) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (97 / 192) false))
                  (Tree.witness (64 / 31) false)))
              (Tree.witness (192 / 89) false)))
          (Tree.witness (32 / 15) false))))
    (Tree.split
      (Tree.witness (185 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 79) false)
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 43) false)
                (Tree.witness (-5 / 64) false))
              (Tree.witness (-5 / 96) false)))
          (Tree.witness (32 / 15) false))
        (Tree.witness (192 / 85) false))))

private theorem cover0RLRLLRRRRL : Exterior true true true (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true true true (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 cover0RLRLLRRRRLTree (by decide +kernel)

private def cover0RLRLLRRRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-27 / 64) true)
      (Tree.witness (41 / 96) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-7 / 16) true)
          (Tree.split
            (Tree.witness (7 / 16) false)
            (Tree.split
              (Tree.witness (91 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (59 / 64) true)
                  (Tree.witness (-43 / 96) true))
                (Tree.witness (7 / 16) false)))))
        (Tree.witness (-89 / 192) true))
      (Tree.witness (5 / 12) false)))

private theorem cover0RLRLLRRRRRLL : Exterior true true true (⟨(1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound true true true (⟨(1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 cover0RLRLLRRRRRLLTree (by decide +kernel)

private def cover0RLRLLRRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-43 / 96) true)
            (Tree.split
              (Tree.witness (-83 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-13 / 192) false)
                  (Tree.witness (-15 / 32) true))
                (Tree.witness (89 / 192) false))))
          (Tree.split
            (Tree.split
              (Tree.witness (-1 / 12) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-5 / 12) true)
                    (Tree.witness (-7 / 96) false))
                  (Tree.witness (-11 / 24) true))
                (Tree.witness (15 / 32) false)))
            (Tree.witness (-17 / 192) false)))
        (Tree.witness (-47 / 96) true))
      (Tree.split
        (Tree.witness (15 / 32) false)
        (Tree.witness (-13 / 24) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-41 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (95 / 192) false)
                    (Tree.witness (-192 / 185) true))
                  (Tree.witness (-43 / 96) true))
                (Tree.witness (15 / 32) false))
              (Tree.split
                (Tree.witness (-48 / 43) true)
                (Tree.witness (23 / 48) false))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-27 / 64) true)
                      (Tree.witness (-96 / 89) true))
                    (Tree.split
                      (Tree.witness (64 / 29) false)
                      (Tree.witness (-13 / 192) false)))
                  (Tree.witness (-85 / 192) true))
                (Tree.witness (91 / 192) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 175) true)
                  (Tree.witness (-83 / 192) true))
                (Tree.split
                  (Tree.witness (59 / 64) true)
                  (Tree.witness (-43 / 96) true))))
            (Tree.split
              (Tree.split
                (Tree.witness (-7 / 96) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (95 / 192) false)
                    (Tree.witness (-5 / 64) false))
                  (Tree.split
                    (Tree.witness (-43 / 96) true)
                    (Tree.witness (-3 / 32) false))))
              (Tree.split
                (Tree.witness (-96 / 91) true)
                (Tree.split
                  (Tree.witness (32 / 15) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-11 / 24) true)
                      (Tree.witness (-64 / 59) true))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-5 / 64) false)
                        (Tree.witness (-192 / 173) true))
                      (Tree.witness (-17 / 192) false))))))))
        (Tree.witness (-43 / 96) true))
      (Tree.split
        (Tree.witness (91 / 192) false)
        (Tree.witness (-97 / 192) true))))

private theorem cover0RLRLLRRRRRLR : Exterior true true true (⟨(1 / 2), (3 / 4), (-1 / 4), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound true true true (⟨(1 / 2), (3 / 4), (-1 / 4), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 cover0RLRLLRRRRRLRTree (by decide +kernel)


private theorem cover0RLRLLRRRRRL : Exterior true true true (⟨(1 / 2), (3 / 4), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (3 / 4), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 = (⟨(1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (3 / 4), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 = (⟨(1 / 2), (3 / 4), (-1 / 4), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(1 / 2), (3 / 4), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 (hl.symm ▸ cover0RLRLLRRRRRLL) (hr.symm ▸ cover0RLRLLRRRRRLR)

private def cover0RLRLLRRRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15 / 32) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-7 / 96) false)
                (Tree.witness (15 / 32) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (61 / 64) true)
                  (Tree.witness (-83 / 192) true))
                (Tree.witness (89 / 192) false))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (47 / 96) false)
                  (Tree.split
                    (Tree.witness (-83 / 192) true)
                    (Tree.witness (192 / 73) false)))
                (Tree.witness (11 / 24) false))
              (Tree.witness (59 / 64) true))
            (Tree.split
              (Tree.witness (-5 / 64) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15 / 16) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (61 / 64) true)
                      (Tree.witness (-1 / 12) false))
                    (Tree.witness (64 / 25) false)))
                (Tree.witness (29 / 32) true)))))
        (Tree.witness (-7 / 16) true))
      (Tree.witness (11 / 24) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15 / 32) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (59 / 64) true)
                  (Tree.witness (-79 / 192) true))
                (Tree.witness (89 / 192) false))
              (Tree.witness (179 / 192) true)))
          (Tree.witness (61 / 64) true))
        (Tree.split
          (Tree.witness (-43 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-41 / 96) true)
              (Tree.split
                (Tree.witness (-5 / 12) true)
                (Tree.witness (79 / 192) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-43 / 96) true)
                    (Tree.witness (96 / 37) false))
                  (Tree.witness (-15 / 32) true))
                (Tree.witness (-29 / 64) true))
              (Tree.split
                (Tree.witness (-16 / 13) true)
                (Tree.split
                  (Tree.witness (169 / 192) true)
                  (Tree.witness (-23 / 48) true)))))))
      (Tree.witness (29 / 64) false)))

private theorem cover0RLRLLRRRRRRL : Exterior true true true (⟨(3 / 4), (1), (-1 / 2), (-1 / 4), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound true true true (⟨(3 / 4), (1), (-1 / 2), (-1 / 4), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 cover0RLRLLRRRRRRLTree (by decide +kernel)

private def cover0RLRLLRRRRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-7 / 96) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-91 / 192) true)
          (Tree.witness (-11 / 96) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-91 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-5 / 48) false)
                (Tree.witness (-95 / 192) true))
              (Tree.witness (-15 / 32) true)))
          (Tree.witness (-1 / 8) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15 / 32) false)
          (Tree.split
            (Tree.witness (-11 / 96) false)
            (Tree.split
              (Tree.witness (-19 / 192) false)
              (Tree.witness (11 / 24) false))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-7 / 64) false)
              (Tree.witness (89 / 192) false))
            (Tree.witness (173 / 192) true))
          (Tree.witness (-3 / 32) false)))
      (Tree.split
        (Tree.witness (-25 / 48) true)
        (Tree.split
          (Tree.witness (-1 / 2) true)
          (Tree.witness (-9 / 64) false)))))

private theorem cover0RLRLLRRRRRRRL : Exterior true true true (⟨(3 / 4), (1), (-1 / 4), (0), (1 / 2), (3 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound true true true (⟨(3 / 4), (1), (-1 / 4), (0), (1 / 2), (3 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 3 cover0RLRLLRRRRRRRLTree (by decide +kernel)

private def cover0RLRLLRRRRRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 59) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-83 / 192) true)
                  (Tree.witness (-1 / 12) false))
                (Tree.witness (-7 / 96) false)))
            (Tree.split
              (Tree.witness (59 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-43 / 96) true)
                  (Tree.witness (-1 / 12) false))
                (Tree.witness (64 / 29) false))))
          (Tree.split
            (Tree.witness (-192 / 175) true)
            (Tree.witness (24 / 11) false)))
        (Tree.split
          (Tree.witness (-17 / 192) false)
          (Tree.witness (-32 / 29) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-7 / 96) false)
            (Tree.witness (192 / 83) false))
          (Tree.witness (64 / 27) false))
        (Tree.witness (-1 / 12) false)))
    (Tree.split
      (Tree.split
        (Tree.witness (-85 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 157) true)
            (Tree.witness (-7 / 64) false))
          (Tree.split
            (Tree.witness (-50000000 / 38852541) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-29 / 64) true)
                (Tree.witness (-19 / 192) false))
              (Tree.witness (-1 / 2) true)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 163) true)
              (Tree.witness (-15 / 32) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-11 / 24) true)
                (Tree.split
                  (Tree.witness (-85 / 192) true)
                  (Tree.witness (-11 / 96) false)))
              (Tree.witness (-1 / 2) true)))
          (Tree.split
            (Tree.witness (-50000000 / 38852541) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-29 / 64) true)
                  (Tree.split
                    (Tree.witness (-43 / 96) true)
                    (Tree.witness (-48 / 41) true)))
                (Tree.witness (192 / 83) false))
              (Tree.witness (-31 / 64) true))))
        (Tree.split
          (Tree.witness (-7 / 64) false)
          (Tree.split
            (Tree.witness (-50000000 / 38852541) true)
            (Tree.split
              (Tree.witness (-5 / 48) false)
              (Tree.split
                (Tree.witness (-23 / 48) true)
                (Tree.witness (-50000000 / 38852541) true))))))))

private theorem cover0RLRLLRRRRRRRRL : Exterior true true true (⟨(3 / 4), (1), (-1 / 4), (0), (3 / 4), (1), (-1 / 2), (-1 / 4), (-1 / 2), (0)⟩ : Box) :=
  check_sound true true true (⟨(3 / 4), (1), (-1 / 4), (0), (3 / 4), (1), (-1 / 2), (-1 / 4), (-1 / 2), (0)⟩ : Box) 4 cover0RLRLLRRRRRRRRLTree (by decide +kernel)

private def cover0RLRLLRRRRRRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (192 / 97) false)
    (Tree.split
      (Tree.split
        (Tree.witness (-31 / 64) true)
        (Tree.split
          (Tree.witness (-31 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-31 / 64) true)
                (Tree.split
                  (Tree.witness (-91 / 192) true)
                  (Tree.witness (-23 / 192) false)))
              (Tree.witness (-101 / 192) true))
            (Tree.witness (27 / 64) false))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (175 / 192) true)
              (Tree.witness (-25 / 48) true))
            (Tree.witness (5 / 12) false))
          (Tree.split
            (Tree.split
              (Tree.witness (83 / 96) true)
              (Tree.witness (-97 / 192) true))
            (Tree.witness (79 / 192) false)))
        (Tree.split
          (Tree.witness (-23 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-7 / 64) false)
              (Tree.witness (-95 / 192) true))
            (Tree.split
              (Tree.witness (83 / 96) true)
              (Tree.witness (-101 / 192) true)))))))

private theorem cover0RLRLLRRRRRRRRR : Exterior true true true (⟨(3 / 4), (1), (-1 / 4), (0), (3 / 4), (1), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound true true true (⟨(3 / 4), (1), (-1 / 4), (0), (3 / 4), (1), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) 4 cover0RLRLLRRRRRRRRRTree (by decide +kernel)


private theorem cover0RLRLLRRRRRRRR : Exterior true true true (⟨(3 / 4), (1), (-1 / 4), (0), (3 / 4), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(3 / 4), (1), (-1 / 4), (0), (3 / 4), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 3 = (⟨(3 / 4), (1), (-1 / 4), (0), (3 / 4), (1), (-1 / 2), (-1 / 4), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(3 / 4), (1), (-1 / 4), (0), (3 / 4), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 3 = (⟨(3 / 4), (1), (-1 / 4), (0), (3 / 4), (1), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(3 / 4), (1), (-1 / 4), (0), (3 / 4), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 3 (hl.symm ▸ cover0RLRLLRRRRRRRRL) (hr.symm ▸ cover0RLRLLRRRRRRRRR)


private theorem cover0RLRLLRRRRRRR : Exterior true true true (⟨(3 / 4), (1), (-1 / 4), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(3 / 4), (1), (-1 / 4), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 = (⟨(3 / 4), (1), (-1 / 4), (0), (1 / 2), (3 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(3 / 4), (1), (-1 / 4), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 = (⟨(3 / 4), (1), (-1 / 4), (0), (3 / 4), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(3 / 4), (1), (-1 / 4), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 (hl.symm ▸ cover0RLRLLRRRRRRRL) (hr.symm ▸ cover0RLRLLRRRRRRRR)


private theorem cover0RLRLLRRRRRR : Exterior true true true (⟨(3 / 4), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(3 / 4), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 = (⟨(3 / 4), (1), (-1 / 2), (-1 / 4), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(3 / 4), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 = (⟨(3 / 4), (1), (-1 / 4), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(3 / 4), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 (hl.symm ▸ cover0RLRLLRRRRRRL) (hr.symm ▸ cover0RLRLLRRRRRRR)


private theorem cover0RLRLLRRRRR : Exterior true true true (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 = (⟨(1 / 2), (3 / 4), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 = (⟨(3 / 4), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 (hl.symm ▸ cover0RLRLLRRRRRL) (hr.symm ▸ cover0RLRLLRRRRRR)


private theorem cover0RLRLLRRRR : Exterior true true true (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover0RLRLLRRRRL) (hr.symm ▸ cover0RLRLLRRRRR)


private theorem cover0RLRLLRRR : Exterior true true true (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover0RLRLLRRRL) (hr.symm ▸ cover0RLRLLRRRR)


private theorem cover0RLRLLRR : Exterior true true true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover0RLRLLRRL) (hr.symm ▸ cover0RLRLLRRR)

public theorem cover0RLRLLRR_checked : Exterior true true true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := cover0RLRLLRR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (35 / 128), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (35 / 128), (9 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRRTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRR_checked : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (35 / 128), (9 / 32)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-50000000 / 18699419) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-17 / 64) true))
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-17 / 64) true)))
              (Tree.witness (-50000000 / 38852541) false))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-17 / 64) true))
              (Tree.witness (-50000000 / 18699419) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-17 / 64) true))
                (Tree.witness (-48 / 37) false))
              (Tree.witness (-50000000 / 38852541) false))))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.witness (-192 / 149) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRLLLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (67 / 128), (17 / 32), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (67 / 128), (17 / 32), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 149) false)
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-17 / 64) true)
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-13 / 48) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.witness (192 / 41) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (-60607241 / 100000000) true))))
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-17 / 64) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-192 / 149) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.witness (-60607241 / 100000000) true))
                      (Tree.witness (25000000 / 5300587) true)))
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-17 / 64) true))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-17 / 64) true))))))))
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.witness (-50000000 / 38852541) false)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRLLLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (67 / 128), (17 / 32), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (67 / 128), (17 / 32), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRLLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) 1 = (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (67 / 128), (17 / 32), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) 1 = (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (67 / 128), (17 / 32), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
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
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-13 / 48) true))
      (Tree.split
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
              (Tree.witness (-192 / 149) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (-17 / 64) true)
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
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.witness (-13 / 48) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.witness (-50000000 / 38852541) false)))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.witness (-50000000 / 38852541) false)))
          (Tree.split
            (Tree.witness (-13 / 48) true)
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRLLRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (67 / 128), (17 / 32), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (67 / 128), (17 / 32), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-60607241 / 100000000) true)))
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
            (Tree.witness (-60607241 / 100000000) true)))))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRLLRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (67 / 128), (17 / 32), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (67 / 128), (17 / 32), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRLLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) 1 = (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (67 / 128), (17 / 32), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) 1 = (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (67 / 128), (17 / 32), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRLL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) 0 = (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) 0 = (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-13 / 48) true)
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-13 / 48) true)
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
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-1638027 / 6250000) true)))))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-1638027 / 6250000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (37 / 64), (75 / 128), (35 / 128), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (37 / 64), (75 / 128), (35 / 128), (9 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (37 / 64), (75 / 128), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (37 / 64), (75 / 128), (17 / 64), (9 / 32)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (37 / 64), (75 / 128), (17 / 64), (9 / 32)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (37 / 64), (75 / 128), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (37 / 64), (75 / 128), (17 / 64), (9 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.witness (-50000000 / 38852541) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRRLLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-48 / 37) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-17 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-50000000 / 38852541) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-48 / 37) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-17 / 64) true)
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.split
                          (Tree.witness (-60607241 / 100000000) true)
                          (Tree.witness (-48 / 37) false)))
                      (Tree.witness (192 / 41) true)))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-48 / 37) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (-192 / 149) false))
                      (Tree.split
                        (Tree.split
                          (Tree.witness (192 / 41) true)
                          (Tree.split
                            (Tree.witness (-60607241 / 100000000) true)
                            (Tree.witness (-1638027 / 6250000) true)))
                        (Tree.witness (-60607241 / 100000000) true))))
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-17 / 64) true))
                (Tree.witness (-48 / 37) false))))))
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.split
            (Tree.witness (-17 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 149) false)
                    (Tree.split
                      (Tree.witness (-17 / 64) true)
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-39 / 64) true)
                            (Tree.witness (-1638027 / 6250000) true))
                          (Tree.split
                            (Tree.witness (-192 / 149) false)
                            (Tree.witness (-1638027 / 6250000) true)))
                        (Tree.witness (-50000000 / 38852541) false))))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-48 / 37) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-48 / 37) false))))))
    (Tree.witness (-50000000 / 38852541) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRRLLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRRLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 1 = (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 1 = (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRRLRLLTree : Tree :=
  (Tree.split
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
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-17 / 64) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true))))
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-17 / 64) true)))
            (Tree.witness (-50000000 / 38852541) false)))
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
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.split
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
                (Tree.witness (-17 / 64) true))
              (Tree.witness (-48 / 37) false))
            (Tree.witness (-50000000 / 38852541) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-192 / 149) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-39 / 64) true))
                  (Tree.witness (-59 / 96) true))))
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRRLRLL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (67 / 128), (135 / 256), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (67 / 128), (135 / 256), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.witness (-192 / 149) false)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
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

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRRLRLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (135 / 256), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (135 / 256), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRRLRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 2 = (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (67 / 128), (135 / 256), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 2 = (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (135 / 256), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRRLRRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-39 / 64) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-17 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-17 / 64) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-17 / 64) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))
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
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.witness (-39 / 64) true))))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.witness (-60607241 / 100000000) true))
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
              (Tree.witness (-17 / 64) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-17 / 64) true)))
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRRLRRLL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (67 / 128), (135 / 256), (75 / 128), (151 / 256), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (67 / 128), (135 / 256), (75 / 128), (151 / 256), (17 / 64), (35 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRRLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRRLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.witness (-192 / 149) false)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.witness (-60607241 / 100000000) true)))))
        (Tree.witness (-50000000 / 38852541) false))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRRLRRLRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (67 / 128), (135 / 256), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (67 / 128), (135 / 256), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRRLRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRRLRRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (-192 / 149) false)
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-39 / 64) true)
                  (Tree.witness (-48 / 37) false)))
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
                (Tree.witness (-17 / 64) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-48 / 37) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-39 / 64) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-39 / 64) true)))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-17 / 64) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.split
          (Tree.witness (-39 / 64) true)
          (Tree.split
            (Tree.witness (-17 / 64) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-60607241 / 100000000) true))))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRRLRRLRRL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-3 / 8), (67 / 128), (135 / 256), (151 / 256), (19 / 32), (69 / 256), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-3 / 8), (67 / 128), (135 / 256), (151 / 256), (19 / 32), (69 / 256), (35 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRRLRRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRRLRRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-17 / 64) true)
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (-17 / 64) true))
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
          (Tree.witness (-17 / 64) true))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRRLRRLRRR : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-97 / 256), (-3 / 8), (67 / 128), (135 / 256), (151 / 256), (19 / 32), (69 / 256), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-89 / 512), (-11 / 64), (-97 / 256), (-3 / 8), (67 / 128), (135 / 256), (151 / 256), (19 / 32), (69 / 256), (35 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRRLRRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRRLRRLRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (67 / 128), (135 / 256), (151 / 256), (19 / 32), (69 / 256), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (67 / 128), (135 / 256), (151 / 256), (19 / 32), (69 / 256), (35 / 128)⟩ : Box) 0 = (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-3 / 8), (67 / 128), (135 / 256), (151 / 256), (19 / 32), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (67 / 128), (135 / 256), (151 / 256), (19 / 32), (69 / 256), (35 / 128)⟩ : Box) 0 = (⟨(-89 / 512), (-11 / 64), (-97 / 256), (-3 / 8), (67 / 128), (135 / 256), (151 / 256), (19 / 32), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (67 / 128), (135 / 256), (151 / 256), (19 / 32), (69 / 256), (35 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRRLRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRRLRRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRRLRRLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (67 / 128), (135 / 256), (151 / 256), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (67 / 128), (135 / 256), (151 / 256), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 4 = (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (67 / 128), (135 / 256), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (67 / 128), (135 / 256), (151 / 256), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 4 = (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (67 / 128), (135 / 256), (151 / 256), (19 / 32), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (67 / 128), (135 / 256), (151 / 256), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRRLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRRLRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRRLRRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (67 / 128), (135 / 256), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (67 / 128), (135 / 256), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 3 = (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (67 / 128), (135 / 256), (75 / 128), (151 / 256), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (67 / 128), (135 / 256), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 3 = (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (67 / 128), (135 / 256), (151 / 256), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (67 / 128), (135 / 256), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRRLRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.witness (-39 / 64) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRRLRRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (135 / 256), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (135 / 256), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRRLRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 2 = (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (67 / 128), (135 / 256), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 2 = (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (135 / 256), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRRLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 1 = (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 1 = (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 0 = (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 0 = (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (-13 / 48) true)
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
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.witness (-17 / 64) true))))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-1638027 / 6250000) true))))))
            (Tree.witness (-1638027 / 6250000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (35 / 128), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (35 / 128), (9 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 3 = (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (37 / 64), (75 / 128), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 3 = (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRRR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRR_checked : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRR
private def cover7LLRLRRRRLRRLLTree : Tree :=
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
                (Tree.split
                  (Tree.witness (-59 / 192) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-59 / 192) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (3 / 32) false)
                          (Tree.witness (-65 / 192) true))
                        (Tree.witness (17 / 192) false)))))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-1638027 / 6250000) true)))))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover7LLRLRRRRLRRLL : Exterior false false false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 3 cover7LLRLRRRRLRRLLTree (by decide +kernel)

private def cover7LLRLRRRRLRRLRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-61 / 192) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-32 / 23) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (-7 / 24) true))
      (Tree.witness (-32 / 23) false)))

private theorem cover7LLRLRRRRLRRLRLLL : Exterior false false false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-1 / 4), (3 / 4), (1), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-1 / 4), (3 / 4), (1), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 1 cover7LLRLRRRRLRRLRLLLTree (by decide +kernel)

private def cover7LLRLRRRRLRRLRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (-96 / 31) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-61 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 139) false)
                      (Tree.split
                        (Tree.witness (-5 / 16) true)
                        (Tree.split
                          (Tree.split
                            (Tree.split
                              (Tree.witness (7 / 64) false)
                              (Tree.witness (-21 / 64) true))
                            (Tree.witness (-19 / 64) true))
                          (Tree.witness (-192 / 139) false))))
                    (Tree.witness (-11 / 32) true))
                  (Tree.split
                    (Tree.witness (-64 / 45) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-192 / 137) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (-61 / 192) true)
                (Tree.witness (-64 / 21) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (5 / 48) false)
                    (Tree.witness (-21 / 64) true))
                  (Tree.split
                    (Tree.witness (17 / 192) false)
                    (Tree.witness (-21 / 64) true)))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-32 / 23) false)
                      (Tree.witness (-139 / 192) true))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-11 / 32) true)
                        (Tree.split
                          (Tree.witness (-21 / 64) true)
                          (Tree.witness (-192 / 137) false)))
                      (Tree.split
                        (Tree.witness (-1 / 3) true)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-67 / 96) true)
                            (Tree.witness (19 / 192) false))
                          (Tree.witness (-23 / 32) true)))))
                  (Tree.split
                    (Tree.witness (19 / 192) false)
                    (Tree.split
                      (Tree.witness (-61 / 192) true)
                      (Tree.witness (3 / 32) false)))))))
          (Tree.witness (-23 / 64) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-24 / 17) false)))
            (Tree.witness (19 / 192) false))
          (Tree.witness (-17 / 48) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 47) false)
            (Tree.split
              (Tree.witness (-192 / 65) true)
              (Tree.witness (-64 / 45) false)))
          (Tree.split
            (Tree.witness (-67 / 192) true)
            (Tree.split
              (Tree.witness (-71 / 192) true)
              (Tree.split
                (Tree.witness (-67 / 192) true)
                (Tree.witness (-16 / 5) true)))))
        (Tree.split
          (Tree.witness (-96 / 67) false)
          (Tree.split
            (Tree.witness (-11 / 32) true)
            (Tree.split
              (Tree.witness (-23 / 64) true)
              (Tree.split
                (Tree.witness (-67 / 192) true)
                (Tree.witness (-192 / 131) false))))))))

private theorem cover7LLRLRRRRLRRLRLLR : Exterior false false false (⟨(-1 / 8), (0), (-1 / 2), (-1 / 4), (3 / 4), (1), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (0), (-1 / 2), (-1 / 4), (3 / 4), (1), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 1 cover7LLRLRRRRLRRLRLLRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRLRLL : Exterior false false false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (3 / 4), (1), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (3 / 4), (1), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 0 = (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-1 / 4), (3 / 4), (1), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (3 / 4), (1), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 0 = (⟨(-1 / 8), (0), (-1 / 2), (-1 / 4), (3 / 4), (1), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (3 / 4), (1), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 0 (hl.symm ▸ cover7LLRLRRRRLRRLRLLL) (hr.symm ▸ cover7LLRLRRRRLRRLRLLR)

private def cover7LLRLRRRRLRRLRLRTree : Tree :=
  (Tree.witness (-3 / 8) true)

private theorem cover7LLRLRRRRLRRLRLR : Exterior false false false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (3 / 4), (1), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (3 / 4), (1), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 0 cover7LLRLRRRRLRRLRLRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRLRL : Exterior false false false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (3 / 4), (1), (-1), (-3 / 4), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (3 / 4), (1), (-1), (-3 / 4), (1 / 2), (1)⟩ : Box) 4 = (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (3 / 4), (1), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (3 / 4), (1), (-1), (-3 / 4), (1 / 2), (1)⟩ : Box) 4 = (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (3 / 4), (1), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (3 / 4), (1), (-1), (-3 / 4), (1 / 2), (1)⟩ : Box) 4 (hl.symm ▸ cover7LLRLRRRRLRRLRLL) (hr.symm ▸ cover7LLRLRRRRLRRLRLR)

private def cover7LLRLRRRRLRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (-16 / 11) false)))
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-7 / 24) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 137) false)
                (Tree.witness (1 / 12) false))
              (Tree.witness (-65 / 192) true))
            (Tree.witness (-1638027 / 6250000) true)))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover7LLRLRRRRLRRLRR : Exterior false false false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (3 / 4), (1), (-3 / 4), (-1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (3 / 4), (1), (-3 / 4), (-1 / 2), (1 / 2), (1)⟩ : Box) 4 cover7LLRLRRRRLRRLRRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRLR : Exterior false false false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (3 / 4), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (3 / 4), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 3 = (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (3 / 4), (1), (-1), (-3 / 4), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (3 / 4), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 3 = (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (3 / 4), (1), (-3 / 4), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (3 / 4), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 3 (hl.symm ▸ cover7LLRLRRRRLRRLRL) (hr.symm ▸ cover7LLRLRRRRLRRLRR)


private theorem cover7LLRLRRRRLRRL : Exterior false false false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 2 = (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 2 = (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (3 / 4), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 2 (hl.symm ▸ cover7LLRLRRRRLRRLL) (hr.symm ▸ cover7LLRLRRRRLRRLR)

public theorem cover7LLRLRRRRLRRL_checked : Exterior false false false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := cover7LLRLRRRRLRRL
private def cover7LRRLRRLRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (64 / 49) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-145 / 192) true)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (-73 / 96) true)
                (Tree.split
                  (Tree.witness (48 / 35) false)
                  (Tree.witness (-49 / 64) true))))
            (Tree.witness (-145 / 192) true))
          (Tree.witness (-49 / 64) true)))
      (Tree.split
        (Tree.witness (64 / 43) false)
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 23) false)
                  (Tree.witness (-143 / 192) true))
                (Tree.witness (48 / 11) true))))
          (Tree.witness (25000000 / 5300587) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 149) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-145 / 192) true)
                (Tree.split
                  (Tree.witness (4 / 3) false)
                  (Tree.witness (-145 / 192) true)))
              (Tree.witness (96 / 79) false))
            (Tree.split
              (Tree.witness (-3 / 4) true)
              (Tree.split
                (Tree.witness (-49 / 64) true)
                (Tree.split
                  (Tree.witness (64 / 51) false)
                  (Tree.witness (-149 / 192) true)))))
          (Tree.witness (24 / 19) false)))
      (Tree.split
        (Tree.witness (96 / 71) false)
        (Tree.split
          (Tree.split
            (Tree.witness (24 / 19) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (4 / 3) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-149 / 192) true)
                          (Tree.witness (24 / 17) false))
                        (Tree.split
                          (Tree.witness (-37 / 48) true)
                          (Tree.witness (64 / 47) false)))
                      (Tree.witness (-49 / 64) true))
                    (Tree.witness (-25 / 32) true)))
                (Tree.witness (192 / 137) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 25) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-73 / 96) true)
                          (Tree.witness (64 / 49) false))
                        (Tree.witness (19 / 192) false))
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-25 / 32) true)
                          (Tree.split
                            (Tree.witness (-16 / 11) false)
                            (Tree.witness (-25 / 32) true)))
                        (Tree.witness (7 / 64) false)))
                    (Tree.witness (24 / 19) false)))
                (Tree.witness (192 / 151) false))))
          (Tree.witness (64 / 49) false)))))

private theorem cover7LRRLRRLRLLLLL : Exterior false false false (⟨(-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 3 cover7LRRLRRLRLLLLLTree (by decide +kernel)

private def cover7LRRLRRLRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-35 / 48) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 45) false)
          (Tree.witness (48 / 35) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-3 / 4) true)
                (Tree.witness (48 / 11) true))
              (Tree.split
                (Tree.witness (-3 / 4) true)
                (Tree.split
                  (Tree.witness (-96 / 67) false)
                  (Tree.split
                    (Tree.witness (-24 / 17) false)
                    (Tree.witness (-73 / 96) true)))))
            (Tree.witness (-192 / 139) false))
          (Tree.split
            (Tree.witness (64 / 15) true)
            (Tree.witness (-149 / 192) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 77) false)
            (Tree.witness (-96 / 71) false))
          (Tree.witness (61 / 64) false))
        (Tree.witness (-37 / 48) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 25) false)
            (Tree.witness (-24 / 17) false))
          (Tree.witness (64 / 49) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 133) false)
                (Tree.split
                  (Tree.witness (-16 / 11) false)
                  (Tree.split
                    (Tree.witness (-96 / 67) false)
                    (Tree.witness (192 / 145) false))))
              (Tree.split
                (Tree.split
                  (Tree.witness (6 / 5) false)
                  (Tree.witness (-49 / 64) true))
                (Tree.split
                  (Tree.witness (192 / 149) false)
                  (Tree.split
                    (Tree.witness (-192 / 131) false)
                    (Tree.witness (64 / 51) false)))))
            (Tree.witness (-96 / 67) false))
          (Tree.split
            (Tree.witness (96 / 77) false)
            (Tree.witness (-149 / 192) true))))))

private theorem cover7LRRLRRLRLLLLR : Exterior false false false (⟨(-1 / 2), (-1 / 4), (0), (1 / 4), (3 / 4), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (-1 / 4), (0), (1 / 4), (3 / 4), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 3 cover7LRRLRRLRLLLLRTree (by decide +kernel)


private theorem cover7LRRLRRLRLLLL : Exterior false false false (⟨(-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 2), (-1 / 4), (0), (1 / 4), (3 / 4), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover7LRRLRRLRLLLLL) (hr.symm ▸ cover7LRRLRRLRLLLLR)

private def cover7LRRLRRLRLLLRTree : Tree :=
  (Tree.split
    (Tree.witness (48 / 37) false)
    (Tree.split
      (Tree.split
        (Tree.witness (-151 / 192) true)
        (Tree.witness (32 / 7) true))
      (Tree.witness (192 / 163) false)))

private theorem cover7LRRLRRLRLLLR : Exterior false false false (⟨(-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 2 cover7LRRLRRLRLLLRTree (by decide +kernel)


private theorem cover7LRRLRRLRLLL : Exterior false false false (⟨(-1 / 2), (-1 / 4), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 2), (-1 / 4), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover7LRRLRRLRLLLL) (hr.symm ▸ cover7LRRLRRLRLLLR)

private def cover7LRRLRRLRLLRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-25 / 32) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-145 / 192) true)
              (Tree.witness (32 / 7) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-149 / 192) true)
              (Tree.witness (32 / 7) true))
            (Tree.split
              (Tree.witness (-25 / 32) true)
              (Tree.witness (4) true))))
        (Tree.witness (32 / 7) true))
      (Tree.witness (-25 / 32) true)))

private theorem cover7LRRLRRLRLLRLLL : Exterior false false false (⟨(-1 / 4), (0), (0), (1 / 4), (1 / 2), (3 / 4), (-1), (-3 / 4), (0), (1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 4), (0), (0), (1 / 4), (1 / 2), (3 / 4), (-1), (-3 / 4), (0), (1 / 2)⟩ : Box) 4 cover7LRRLRRLRLLRLLLTree (by decide +kernel)

private def cover7LRRLRRLRLLRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (-19 / 24) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (23 / 192) false)
                    (Tree.witness (-149 / 192) true))
                  (Tree.witness (-51 / 64) true))
                (Tree.witness (-77 / 96) true))
              (Tree.split
                (Tree.witness (192 / 47) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (64 / 15) true)
                    (Tree.split
                      (Tree.witness (48 / 11) true)
                      (Tree.witness (19 / 192) false)))
                  (Tree.witness (-51 / 64) true))))
            (Tree.split
              (Tree.witness (5 / 48) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (11 / 96) false)
                  (Tree.witness (48 / 35) false))
                (Tree.witness (19 / 192) false))))
          (Tree.split
            (Tree.split
              (Tree.witness (-151 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (96 / 23) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (24 / 17) false)
                          (Tree.witness (-19 / 24) true))
                        (Tree.witness (4) true)))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-151 / 192) true)
                        (Tree.witness (192 / 47) true))
                      (Tree.split
                        (Tree.witness (-151 / 192) true)
                        (Tree.witness (48 / 35) false))))
                  (Tree.witness (192 / 47) true))
                (Tree.witness (-151 / 192) true)))
            (Tree.split
              (Tree.witness (-149 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (5 / 48) false)
                        (Tree.witness (192 / 137) false))
                      (Tree.witness (3 / 32) false))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-25 / 32) true)
                        (Tree.split
                          (Tree.witness (32 / 23) false)
                          (Tree.split
                            (Tree.witness (19 / 192) false)
                            (Tree.witness (-77 / 96) true))))
                      (Tree.witness (5 / 48) false)))
                  (Tree.split
                    (Tree.witness (64 / 49) false)
                    (Tree.split
                      (Tree.witness (-19 / 24) true)
                      (Tree.split
                        (Tree.witness (-13 / 16) true)
                        (Tree.witness (192 / 143) false)))))
                (Tree.split
                  (Tree.witness (3 / 32) false)
                  (Tree.witness (-79 / 96) true))))))
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 43) true)
            (Tree.split
              (Tree.witness (-79 / 96) true)
              (Tree.witness (96 / 23) true)))
          (Tree.witness (-77 / 96) true)))
      (Tree.witness (-155 / 192) true)))

private theorem cover7LRRLRRLRLLRLLR : Exterior false false false (⟨(-1 / 4), (0), (0), (1 / 4), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 4), (0), (0), (1 / 4), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (0), (1 / 2)⟩ : Box) 4 cover7LRRLRRLRLLRLLRTree (by decide +kernel)


private theorem cover7LRRLRRLRLLRLL : Exterior false false false (⟨(-1 / 4), (0), (0), (1 / 4), (1 / 2), (3 / 4), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (0), (1 / 4), (1 / 2), (3 / 4), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 4), (0), (0), (1 / 4), (1 / 2), (3 / 4), (-1), (-3 / 4), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (0), (1 / 4), (1 / 2), (3 / 4), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 4), (0), (0), (1 / 4), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 4), (0), (0), (1 / 4), (1 / 2), (3 / 4), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover7LRRLRRLRLLRLLL) (hr.symm ▸ cover7LRRLRRLRLLRLLR)

private def cover7LRRLRRLRLLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-49 / 64) true)
    (Tree.split
      (Tree.witness (-155 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-149 / 192) true)
              (Tree.split
                (Tree.witness (-155 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-64 / 43) false)
                        (Tree.split
                          (Tree.witness (-19 / 24) true)
                          (Tree.split
                            (Tree.witness (-64 / 43) false)
                            (Tree.witness (-19 / 24) true))))
                      (Tree.witness (-151 / 192) true))
                    (Tree.witness (-155 / 192) true))
                  (Tree.witness (-13 / 16) true))))
            (Tree.witness (-77 / 96) true))
          (Tree.witness (-79 / 96) true))
        (Tree.witness (-53 / 64) true))))

private theorem cover7LRRLRRLRLLRLR : Exterior false false false (⟨(-1 / 4), (0), (0), (1 / 4), (3 / 4), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 4), (0), (0), (1 / 4), (3 / 4), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 3 cover7LRRLRRLRLLRLRTree (by decide +kernel)


private theorem cover7LRRLRRLRLLRL : Exterior false false false (⟨(-1 / 4), (0), (0), (1 / 4), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (0), (1 / 4), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 4), (0), (0), (1 / 4), (1 / 2), (3 / 4), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (0), (1 / 4), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 4), (0), (0), (1 / 4), (3 / 4), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 4), (0), (0), (1 / 4), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover7LRRLRRLRLLRLL) (hr.symm ▸ cover7LRRLRRLRLLRLR)

private def cover7LRRLRRLRLLRRTree : Tree :=
  (Tree.witness (-51 / 64) true)

private theorem cover7LRRLRRLRLLRR : Exterior false false false (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 2 cover7LRRLRRLRLLRRTree (by decide +kernel)


private theorem cover7LRRLRRLRLLR : Exterior false false false (⟨(-1 / 4), (0), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 4), (0), (0), (1 / 4), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 4), (0), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover7LRRLRRLRLLRL) (hr.symm ▸ cover7LRRLRRLRLLRR)


private theorem cover7LRRLRRLRLL : Exterior false false false (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 2), (-1 / 4), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 4), (0), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover7LRRLRRLRLLL) (hr.symm ▸ cover7LRRLRRLRLLR)

private def cover7LRRLRRLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (16 / 11) false)
      (Tree.split
        (Tree.witness (64 / 45) false)
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 67) false)
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 71) false)
                (Tree.witness (-3 / 2) false))
              (Tree.witness (64 / 47) false)))
          (Tree.witness (64 / 43) false))))
    (Tree.witness (192 / 49) true))

private theorem cover7LRRLRRLRLRL : Exterior false false false (⟨(-1 / 2), (-1 / 4), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (-1 / 4), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 1 cover7LRRLRRLRLRLTree (by decide +kernel)

private def cover7LRRLRRLRLRRLLTree : Tree :=
  (Tree.split
    (Tree.witness (192 / 49) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 23) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 49) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 47) true)
                      (Tree.split
                        (Tree.witness (192 / 47) true)
                        (Tree.split
                          (Tree.witness (-49 / 64) true)
                          (Tree.witness (4) true))))
                    (Tree.witness (64 / 15) true)))
                (Tree.witness (4) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 47) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (48 / 35) false)
                        (Tree.witness (1 / 12) false))
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (192 / 143) false)
                            (Tree.witness (-77 / 96) true))
                          (Tree.witness (24 / 17) false))
                        (Tree.witness (3 / 32) false)))
                    (Tree.split
                      (Tree.witness (64 / 17) true)
                      (Tree.split
                        (Tree.witness (4) true)
                        (Tree.split
                          (Tree.witness (-157 / 192) true)
                          (Tree.witness (64 / 17) true))))))
                (Tree.witness (96 / 67) false))))
          (Tree.witness (4) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 25) true)
              (Tree.split
                (Tree.witness (17 / 192) false)
                (Tree.split
                  (Tree.witness (192 / 53) true)
                  (Tree.witness (1 / 12) false))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (96 / 25) true)
                      (Tree.witness (-51 / 64) true))
                    (Tree.witness (-13 / 16) true))
                  (Tree.witness (-79 / 96) true))
                (Tree.witness (48 / 13) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (1 / 12) false)
                    (Tree.witness (-53 / 64) true))
                  (Tree.witness (-5 / 6) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 137) false)
                      (Tree.split
                        (Tree.witness (32 / 23) false)
                        (Tree.witness (1 / 12) false)))
                    (Tree.witness (64 / 17) true))
                  (Tree.split
                    (Tree.witness (7 / 96) false)
                    (Tree.witness (-53 / 64) true))))))
          (Tree.split
            (Tree.witness (192 / 47) true)
            (Tree.split
              (Tree.witness (96 / 23) true)
              (Tree.split
                (Tree.witness (-41 / 48) true)
                (Tree.witness (192 / 49) true))))))
      (Tree.witness (192 / 137) false)))

private theorem cover7LRRLRRLRLRRLL : Exterior false false false (⟨(-1 / 4), (0), (0), (1 / 4), (1 / 2), (3 / 4), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 4), (0), (0), (1 / 4), (1 / 2), (3 / 4), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 3 cover7LRRLRRLRLRRLLTree (by decide +kernel)

private def cover7LRRLRRLRLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 49) true)
          (Tree.split
            (Tree.witness (96 / 25) true)
            (Tree.split
              (Tree.witness (-145 / 192) true)
              (Tree.witness (48 / 13) true))))
        (Tree.witness (64 / 15) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 49) true)
            (Tree.split
              (Tree.witness (-51 / 64) true)
              (Tree.witness (64 / 17) true)))
          (Tree.witness (-149 / 192) true))
        (Tree.witness (-19 / 24) true)))
    (Tree.witness (32 / 9) true))

private theorem cover7LRRLRRLRLRRLRL : Exterior false false false (⟨(-1 / 4), (0), (0), (1 / 4), (3 / 4), (1), (-1), (-3 / 4), (1 / 2), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 4), (0), (0), (1 / 4), (3 / 4), (1), (-1), (-3 / 4), (1 / 2), (1)⟩ : Box) 4 cover7LRRLRRLRLRRLRLTree (by decide +kernel)

private def cover7LRRLRRLRLRRLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 45) false)
              (Tree.witness (-192 / 131) false))
            (Tree.witness (192 / 49) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 25) true)
                (Tree.split
                  (Tree.witness (-51 / 64) true)
                  (Tree.witness (32 / 23) false)))
              (Tree.witness (-151 / 192) true))
            (Tree.witness (-77 / 96) true)))
        (Tree.witness (64 / 45) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 145) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 127) false)
                    (Tree.split
                      (Tree.witness (19 / 192) false)
                      (Tree.witness (192 / 145) false)))
                  (Tree.witness (192 / 137) false)))
              (Tree.witness (-64 / 43) false))
            (Tree.witness (32 / 25) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-51 / 64) true)
                  (Tree.split
                    (Tree.witness (192 / 137) false)
                    (Tree.witness (-19 / 24) true)))
                (Tree.split
                  (Tree.witness (-25 / 32) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (3 / 32) false)
                      (Tree.witness (48 / 35) false))
                    (Tree.witness (1 / 12) false))))
              (Tree.witness (-48 / 31) false))
            (Tree.witness (-155 / 192) true)))
        (Tree.split
          (Tree.witness (24 / 17) false)
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 35) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-32 / 21) false)
                    (Tree.split
                      (Tree.witness (-32 / 21) false)
                      (Tree.witness (-155 / 192) true)))
                  (Tree.witness (192 / 133) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 125) false)
                    (Tree.split
                      (Tree.witness (-192 / 125) false)
                      (Tree.witness (-51 / 64) true)))
                  (Tree.witness (32 / 23) false))))
            (Tree.witness (48 / 35) false)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 131) false)
          (Tree.witness (-77 / 96) true))
        (Tree.split
          (Tree.witness (24 / 17) false)
          (Tree.split
            (Tree.witness (-192 / 127) false)
            (Tree.witness (-25 / 32) true))))
      (Tree.split
        (Tree.witness (-32 / 21) false)
        (Tree.split
          (Tree.witness (-192 / 125) false)
          (Tree.split
            (Tree.witness (-32 / 21) false)
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 47) false)
                (Tree.split
                  (Tree.witness (-157 / 192) true)
                  (Tree.witness (32 / 23) false)))
              (Tree.witness (-155 / 192) true)))))))

private theorem cover7LRRLRRLRLRRLRRLLL : Exterior false false false (⟨(-1 / 4), (-1 / 8), (0), (1 / 8), (3 / 4), (1), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 4), (-1 / 8), (0), (1 / 8), (3 / 4), (1), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) 2 cover7LRRLRRLRLRRLRRLLLTree (by decide +kernel)

private def cover7LRRLRRLRLRRLRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (96 / 23) true)
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 47) false)
          (Tree.witness (-5 / 6) true))
        (Tree.witness (96 / 25) true)))
    (Tree.split
      (Tree.witness (96 / 25) true)
      (Tree.split
        (Tree.witness (-79 / 96) true)
        (Tree.witness (32 / 25) false))))

private theorem cover7LRRLRRLRLRRLRRLLR : Exterior false false false (⟨(-1 / 4), (-1 / 8), (1 / 8), (1 / 4), (3 / 4), (1), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 4), (-1 / 8), (1 / 8), (1 / 4), (3 / 4), (1), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) 2 cover7LRRLRRLRLRRLRRLLRTree (by decide +kernel)


private theorem cover7LRRLRRLRLRRLRRLL : Exterior false false false (⟨(-1 / 4), (-1 / 8), (0), (1 / 4), (3 / 4), (1), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (0), (1 / 4), (3 / 4), (1), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) 1 = (⟨(-1 / 4), (-1 / 8), (0), (1 / 8), (3 / 4), (1), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (0), (1 / 4), (3 / 4), (1), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) 1 = (⟨(-1 / 4), (-1 / 8), (1 / 8), (1 / 4), (3 / 4), (1), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 4), (-1 / 8), (0), (1 / 4), (3 / 4), (1), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) 1 (hl.symm ▸ cover7LRRLRRLRLRRLRRLLL) (hr.symm ▸ cover7LRRLRRLRLRRLRRLLR)

private def cover7LRRLRRLRLRRLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-155 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 13) true)
                (Tree.split
                  (Tree.witness (-37 / 48) true)
                  (Tree.split
                    (Tree.witness (-155 / 192) true)
                    (Tree.witness (192 / 53) true))))
              (Tree.witness (-19 / 24) true))
            (Tree.witness (-77 / 96) true)))
        (Tree.split
          (Tree.witness (-157 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (96 / 71) false)
                      (Tree.witness (-157 / 192) true))
                    (Tree.witness (24 / 17) false))
                  (Tree.split
                    (Tree.witness (5 / 64) false)
                    (Tree.split
                      (Tree.witness (192 / 137) false)
                      (Tree.witness (7 / 96) false))))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-155 / 192) true)
                    (Tree.split
                      (Tree.witness (192 / 137) false)
                      (Tree.witness (-155 / 192) true)))
                  (Tree.split
                    (Tree.witness (-155 / 192) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (64 / 47) false)
                          (Tree.split
                            (Tree.witness (96 / 71) false)
                            (Tree.witness (7 / 96) false)))
                        (Tree.witness (48 / 35) false))
                      (Tree.witness (-77 / 96) true)))))
              (Tree.split
                (Tree.split
                  (Tree.witness (-77 / 96) true)
                  (Tree.split
                    (Tree.witness (-5 / 6) true)
                    (Tree.witness (48 / 13) true)))
                (Tree.witness (-79 / 96) true)))
            (Tree.witness (-13 / 16) true))))
      (Tree.split
        (Tree.witness (-51 / 64) true)
        (Tree.split
          (Tree.witness (-5 / 6) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-77 / 96) true)
                  (Tree.split
                    (Tree.witness (-79 / 96) true)
                    (Tree.split
                      (Tree.witness (-48 / 31) false)
                      (Tree.witness (-53 / 64) true))))
                (Tree.witness (-157 / 192) true))
              (Tree.witness (-5 / 6) true))
            (Tree.witness (-161 / 192) true)))))
    (Tree.witness (-79 / 96) true))

private theorem cover7LRRLRRLRLRRLRRLR : Exterior false false false (⟨(-1 / 8), (0), (0), (1 / 4), (3 / 4), (1), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (0), (0), (1 / 4), (3 / 4), (1), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) 1 cover7LRRLRRLRLRRLRRLRTree (by decide +kernel)


private theorem cover7LRRLRRLRLRRLRRL : Exterior false false false (⟨(-1 / 4), (0), (0), (1 / 4), (3 / 4), (1), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (0), (1 / 4), (3 / 4), (1), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) 0 = (⟨(-1 / 4), (-1 / 8), (0), (1 / 4), (3 / 4), (1), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (0), (1 / 4), (3 / 4), (1), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) 0 = (⟨(-1 / 8), (0), (0), (1 / 4), (3 / 4), (1), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 4), (0), (0), (1 / 4), (3 / 4), (1), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) 0 (hl.symm ▸ cover7LRRLRRLRLRRLRRLL) (hr.symm ▸ cover7LRRLRRLRLRRLRRLR)

private def cover7LRRLRRLRLRRLRRRLTree : Tree :=
  (Tree.witness (4 / 3) false)

private theorem cover7LRRLRRLRLRRLRRRL : Exterior false false false (⟨(-1 / 4), (-1 / 8), (0), (1 / 4), (3 / 4), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 4), (-1 / 8), (0), (1 / 4), (3 / 4), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 1 cover7LRRLRRLRLRRLRRRLTree (by decide +kernel)

private def cover7LRRLRRLRLRRLRRRRLLTree : Tree :=
  (Tree.split
    (Tree.witness (192 / 55) true)
    (Tree.split
      (Tree.split
        (Tree.witness (96 / 71) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 23) false)
              (Tree.split
                (Tree.witness (1 / 16) false)
                (Tree.witness (24 / 17) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (-77 / 96) true)
                (Tree.witness (192 / 137) false))
              (Tree.split
                (Tree.witness (7 / 96) false)
                (Tree.split
                  (Tree.witness (32 / 23) false)
                  (Tree.witness (13 / 192) false)))))
          (Tree.split
            (Tree.witness (32 / 9) true)
            (Tree.witness (-79 / 96) true))))
      (Tree.witness (24 / 17) false)))

private theorem cover7LRRLRRLRLRRLRRRRLL : Exterior false false false (⟨(-1 / 8), (0), (0), (1 / 8), (3 / 4), (7 / 8), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (0), (0), (1 / 8), (3 / 4), (7 / 8), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 3 cover7LRRLRRLRLRRLRRRRLLTree (by decide +kernel)

private def cover7LRRLRRLRLRRLRRRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 55) true)
          (Tree.split
            (Tree.witness (32 / 9) true)
            (Tree.split
              (Tree.witness (-19 / 24) true)
              (Tree.witness (96 / 67) false))))
        (Tree.witness (64 / 17) true))
      (Tree.witness (-151 / 192) true))
    (Tree.witness (192 / 137) false))

private theorem cover7LRRLRRLRLRRLRRRRLRL : Exterior false false false (⟨(-1 / 8), (0), (0), (1 / 8), (7 / 8), (1), (-3 / 4), (-5 / 8), (3 / 4), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (0), (0), (1 / 8), (7 / 8), (1), (-3 / 4), (-5 / 8), (3 / 4), (1)⟩ : Box) 4 cover7LRRLRRLRLRRLRRRRLRLTree (by decide +kernel)

private def cover7LRRLRRLRLRRLRRRRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 45) false)
              (Tree.witness (-19 / 24) true))
            (Tree.witness (96 / 67) false))
          (Tree.split
            (Tree.split
              (Tree.witness (4 / 3) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-13 / 16) true)
                      (Tree.witness (192 / 137) false))
                    (Tree.witness (7 / 96) false))
                  (Tree.witness (-155 / 192) true))
                (Tree.witness (-79 / 96) true)))
            (Tree.witness (192 / 139) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (-25 / 32) true)
            (Tree.witness (48 / 35) false))
          (Tree.witness (-192 / 121) false)))
      (Tree.split
        (Tree.witness (64 / 47) false)
        (Tree.split
          (Tree.witness (-155 / 192) true)
          (Tree.split
            (Tree.witness (-5 / 6) true)
            (Tree.witness (192 / 139) false)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-79 / 96) true)
            (Tree.split
              (Tree.witness (192 / 139) false)
              (Tree.witness (-79 / 96) true)))
          (Tree.split
            (Tree.witness (-53 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 23) false)
                    (Tree.witness (13 / 192) false))
                  (Tree.witness (-51 / 64) true))
                (Tree.witness (-79 / 96) true))
              (Tree.witness (-53 / 64) true))))
        (Tree.witness (-157 / 192) true))
      (Tree.witness (-5 / 6) true)))

private theorem cover7LRRLRRLRLRRLRRRRLRRL : Exterior false false false (⟨(-1 / 8), (0), (0), (1 / 8), (7 / 8), (1), (-5 / 8), (-1 / 2), (3 / 4), (7 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (0), (0), (1 / 8), (7 / 8), (1), (-5 / 8), (-1 / 2), (3 / 4), (7 / 8)⟩ : Box) 0 cover7LRRLRRLRLRRLRRRRLRRLTree (by decide +kernel)

private def cover7LRRLRRLRLRRLRRRRLRRRTree : Tree :=
  (Tree.split
    (Tree.witness (32 / 23) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (24 / 17) false)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 137) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 139) false)
                  (Tree.split
                    (Tree.witness (-77 / 96) true)
                    (Tree.witness (1 / 16) false)))
                (Tree.witness (-79 / 96) true)))
            (Tree.witness (24 / 17) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 23) false)
              (Tree.witness (-13 / 16) true))
            (Tree.witness (24 / 17) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 47) false)
                  (Tree.split
                    (Tree.witness (96 / 71) false)
                    (Tree.split
                      (Tree.witness (-13 / 16) true)
                      (Tree.witness (48 / 35) false))))
                (Tree.witness (-13 / 16) true))
              (Tree.witness (-157 / 192) true))
            (Tree.split
              (Tree.witness (192 / 137) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 139) false)
                  (Tree.split
                    (Tree.witness (192 / 139) false)
                    (Tree.split
                      (Tree.witness (-13 / 16) true)
                      (Tree.witness (-11 / 32) true))))
                (Tree.witness (-155 / 192) true))))))
      (Tree.witness (192 / 143) false)))

private theorem cover7LRRLRRLRLRRLRRRRLRRR : Exterior false false false (⟨(-1 / 8), (0), (0), (1 / 8), (7 / 8), (1), (-5 / 8), (-1 / 2), (7 / 8), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (0), (0), (1 / 8), (7 / 8), (1), (-5 / 8), (-1 / 2), (7 / 8), (1)⟩ : Box) 0 cover7LRRLRRLRLRRLRRRRLRRRTree (by decide +kernel)


private theorem cover7LRRLRRLRLRRLRRRRLRR : Exterior false false false (⟨(-1 / 8), (0), (0), (1 / 8), (7 / 8), (1), (-5 / 8), (-1 / 2), (3 / 4), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (0), (1 / 8), (7 / 8), (1), (-5 / 8), (-1 / 2), (3 / 4), (1)⟩ : Box) 4 = (⟨(-1 / 8), (0), (0), (1 / 8), (7 / 8), (1), (-5 / 8), (-1 / 2), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (0), (1 / 8), (7 / 8), (1), (-5 / 8), (-1 / 2), (3 / 4), (1)⟩ : Box) 4 = (⟨(-1 / 8), (0), (0), (1 / 8), (7 / 8), (1), (-5 / 8), (-1 / 2), (7 / 8), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (0), (0), (1 / 8), (7 / 8), (1), (-5 / 8), (-1 / 2), (3 / 4), (1)⟩ : Box) 4 (hl.symm ▸ cover7LRRLRRLRLRRLRRRRLRRL) (hr.symm ▸ cover7LRRLRRLRLRRLRRRRLRRR)


private theorem cover7LRRLRRLRLRRLRRRRLR : Exterior false false false (⟨(-1 / 8), (0), (0), (1 / 8), (7 / 8), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (0), (1 / 8), (7 / 8), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 3 = (⟨(-1 / 8), (0), (0), (1 / 8), (7 / 8), (1), (-3 / 4), (-5 / 8), (3 / 4), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (0), (1 / 8), (7 / 8), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 3 = (⟨(-1 / 8), (0), (0), (1 / 8), (7 / 8), (1), (-5 / 8), (-1 / 2), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (0), (0), (1 / 8), (7 / 8), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 3 (hl.symm ▸ cover7LRRLRRLRLRRLRRRRLRL) (hr.symm ▸ cover7LRRLRRLRLRRLRRRRLRR)


private theorem cover7LRRLRRLRLRRLRRRRL : Exterior false false false (⟨(-1 / 8), (0), (0), (1 / 8), (3 / 4), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (0), (1 / 8), (3 / 4), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 2 = (⟨(-1 / 8), (0), (0), (1 / 8), (3 / 4), (7 / 8), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (0), (1 / 8), (3 / 4), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 2 = (⟨(-1 / 8), (0), (0), (1 / 8), (7 / 8), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (0), (0), (1 / 8), (3 / 4), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 2 (hl.symm ▸ cover7LRRLRRLRLRRLRRRRLL) (hr.symm ▸ cover7LRRLRRLRLRRLRRRRLR)

private def cover7LRRLRRLRLRRLRRRRRTree : Tree :=
  (Tree.witness (192 / 55) true)

private theorem cover7LRRLRRLRLRRLRRRRR : Exterior false false false (⟨(-1 / 8), (0), (1 / 8), (1 / 4), (3 / 4), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (0), (1 / 8), (1 / 4), (3 / 4), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 2 cover7LRRLRRLRLRRLRRRRRTree (by decide +kernel)


private theorem cover7LRRLRRLRLRRLRRRR : Exterior false false false (⟨(-1 / 8), (0), (0), (1 / 4), (3 / 4), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (0), (1 / 4), (3 / 4), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 1 = (⟨(-1 / 8), (0), (0), (1 / 8), (3 / 4), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (0), (1 / 4), (3 / 4), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 1 = (⟨(-1 / 8), (0), (1 / 8), (1 / 4), (3 / 4), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (0), (0), (1 / 4), (3 / 4), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 1 (hl.symm ▸ cover7LRRLRRLRLRRLRRRRL) (hr.symm ▸ cover7LRRLRRLRLRRLRRRRR)


private theorem cover7LRRLRRLRLRRLRRR : Exterior false false false (⟨(-1 / 4), (0), (0), (1 / 4), (3 / 4), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (0), (1 / 4), (3 / 4), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 0 = (⟨(-1 / 4), (-1 / 8), (0), (1 / 4), (3 / 4), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (0), (1 / 4), (3 / 4), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 0 = (⟨(-1 / 8), (0), (0), (1 / 4), (3 / 4), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 4), (0), (0), (1 / 4), (3 / 4), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 0 (hl.symm ▸ cover7LRRLRRLRLRRLRRRL) (hr.symm ▸ cover7LRRLRRLRLRRLRRRR)


private theorem cover7LRRLRRLRLRRLRR : Exterior false false false (⟨(-1 / 4), (0), (0), (1 / 4), (3 / 4), (1), (-3 / 4), (-1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (0), (1 / 4), (3 / 4), (1), (-3 / 4), (-1 / 2), (1 / 2), (1)⟩ : Box) 4 = (⟨(-1 / 4), (0), (0), (1 / 4), (3 / 4), (1), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (0), (1 / 4), (3 / 4), (1), (-3 / 4), (-1 / 2), (1 / 2), (1)⟩ : Box) 4 = (⟨(-1 / 4), (0), (0), (1 / 4), (3 / 4), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 4), (0), (0), (1 / 4), (3 / 4), (1), (-3 / 4), (-1 / 2), (1 / 2), (1)⟩ : Box) 4 (hl.symm ▸ cover7LRRLRRLRLRRLRRL) (hr.symm ▸ cover7LRRLRRLRLRRLRRR)


private theorem cover7LRRLRRLRLRRLR : Exterior false false false (⟨(-1 / 4), (0), (0), (1 / 4), (3 / 4), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (0), (1 / 4), (3 / 4), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 3 = (⟨(-1 / 4), (0), (0), (1 / 4), (3 / 4), (1), (-1), (-3 / 4), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (0), (1 / 4), (3 / 4), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 3 = (⟨(-1 / 4), (0), (0), (1 / 4), (3 / 4), (1), (-3 / 4), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 4), (0), (0), (1 / 4), (3 / 4), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 3 (hl.symm ▸ cover7LRRLRRLRLRRLRL) (hr.symm ▸ cover7LRRLRRLRLRRLRR)


private theorem cover7LRRLRRLRLRRL : Exterior false false false (⟨(-1 / 4), (0), (0), (1 / 4), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (0), (1 / 4), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 2 = (⟨(-1 / 4), (0), (0), (1 / 4), (1 / 2), (3 / 4), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (0), (1 / 4), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 2 = (⟨(-1 / 4), (0), (0), (1 / 4), (3 / 4), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 4), (0), (0), (1 / 4), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 2 (hl.symm ▸ cover7LRRLRRLRLRRLL) (hr.symm ▸ cover7LRRLRRLRLRRLR)

private def cover7LRRLRRLRLRRRTree : Tree :=
  (Tree.witness (192 / 53) true)

private theorem cover7LRRLRRLRLRRR : Exterior false false false (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 2 cover7LRRLRRLRLRRRTree (by decide +kernel)


private theorem cover7LRRLRRLRLRR : Exterior false false false (⟨(-1 / 4), (0), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 1 = (⟨(-1 / 4), (0), (0), (1 / 4), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 1 = (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 4), (0), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 1 (hl.symm ▸ cover7LRRLRRLRLRRL) (hr.symm ▸ cover7LRRLRRLRLRRR)


private theorem cover7LRRLRRLRLR : Exterior false false false (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 0 = (⟨(-1 / 2), (-1 / 4), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 0 = (⟨(-1 / 4), (0), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 0 (hl.symm ▸ cover7LRRLRRLRLRL) (hr.symm ▸ cover7LRRLRRLRLRR)


private theorem cover7LRRLRRLRL : Exterior false false false (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 = (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 = (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover7LRRLRRLRLL) (hr.symm ▸ cover7LRRLRRLRLR)

public theorem cover7LRRLRRLRL_checked : Exterior false false false (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1)⟩ : Box) := cover7LRRLRRLRL

end CFM.Six.PhaseCover
