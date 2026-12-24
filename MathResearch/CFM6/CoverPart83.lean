module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover3LLRRLRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192 / 49) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 9) true)
            (Tree.split
              (Tree.witness (-192 / 25) true)
              (Tree.split
                (Tree.witness (192 / 49) false)
                (Tree.split
                  (Tree.witness (163 / 192) false)
                  (Tree.witness (-96 / 11) true)))))
          (Tree.witness (64 / 15) false))
        (Tree.witness (-64 / 7) true)))
    (Tree.split
      (Tree.witness (4) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (48 / 11) false)
            (Tree.split
              (Tree.split
                (Tree.witness (4) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-21 / 32) true)
                    (Tree.witness (83 / 96) false))
                  (Tree.witness (64 / 17) false)))
              (Tree.split
                (Tree.witness (64 / 15) false)
                (Tree.witness (-61 / 96) true))))
          (Tree.witness (64 / 15) false))
        (Tree.witness (192 / 53) false))))

private theorem cover3LLRRLRLLLL : Exterior true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 0 cover3LLRRLRLLLLTree (by decide +kernel)

private def cover3LLRRLRLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (51 / 64) false)
          (Tree.split
            (Tree.witness (13 / 16) false)
            (Tree.split
              (Tree.witness (149 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 25) false)
                  (Tree.witness (19 / 24) false))
                (Tree.witness (37 / 48) false)))))
        (Tree.witness (3 / 4) false))
      (Tree.witness (35 / 48) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-29 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-7 / 48) true)
                (Tree.witness (51 / 64) false))
              (Tree.witness (-31 / 192) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-29 / 192) true)
                (Tree.witness (96 / 25) false))
              (Tree.witness (-1 / 6) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 25) false)
                  (Tree.witness (-1 / 6) true))
                (Tree.witness (64 / 17) false))
              (Tree.witness (-7 / 48) true))))
        (Tree.witness (-3 / 16) true))
      (Tree.split
        (Tree.witness (96 / 25) false)
        (Tree.witness (35 / 48) false))))

private theorem cover3LLRRLRLLLRLL : Exterior true false false (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 cover3LLRRLRLLLRLLTree (by decide +kernel)

private def cover3LLRRLRLLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (13 / 16) false)
        (Tree.split
          (Tree.split
            (Tree.witness (151 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (53 / 64) false)
                  (Tree.split
                    (Tree.witness (48 / 13) false)
                    (Tree.split
                      (Tree.witness (13 / 16) false)
                      (Tree.witness (48 / 13) false))))
                (Tree.witness (157 / 192) false))
              (Tree.witness (25 / 32) false)))
          (Tree.split
            (Tree.witness (19 / 24) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (5 / 6) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (157 / 192) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-192 / 19) true)
                          (Tree.witness (-23 / 32) true))
                        (Tree.witness (157 / 192) false)))
                    (Tree.split
                      (Tree.witness (-133 / 192) true)
                      (Tree.split
                        (Tree.witness (-35 / 48) true)
                        (Tree.witness (157 / 192) false)))))
                (Tree.witness (53 / 64) false))
              (Tree.witness (19 / 24) false)))))
      (Tree.witness (151 / 192) false))
    (Tree.witness (145 / 192) false))

private theorem cover3LLRRLRLLLRLRL : Exterior true false false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 cover3LLRRLRLLLRLRLTree (by decide +kernel)

private def cover3LLRRLRLLLRLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-8) true)
          (Tree.witness (-5 / 32) true))
        (Tree.witness (157 / 192) false))
      (Tree.split
        (Tree.witness (-29 / 192) true)
        (Tree.witness (-192 / 19) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 13) true)
          (Tree.split
            (Tree.witness (-192 / 25) true)
            (Tree.split
              (Tree.split
                (Tree.witness (157 / 192) false)
                (Tree.witness (-5 / 32) true))
              (Tree.witness (-96 / 11) true))))
        (Tree.witness (53 / 64) false))
      (Tree.witness (-192 / 19) true)))

private theorem cover3LLRRLRLLLRLRRLLL : Exterior true false false (⟨(-1 / 2), (-3 / 8), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (-3 / 8), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) 1 cover3LLRRLRLLLRLRRLLLTree (by decide +kernel)

private def cover3LLRRLRLLLRLRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (48 / 13) false)
          (Tree.split
            (Tree.witness (-7 / 48) true)
            (Tree.split
              (Tree.witness (-5 / 32) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-9 / 64) true)
                  (Tree.witness (192 / 55) false))
                (Tree.witness (-5 / 32) true)))))
        (Tree.witness (48 / 13) false))
      (Tree.split
        (Tree.witness (-9 / 64) true)
        (Tree.witness (192 / 53) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 23) true)
            (Tree.split
              (Tree.witness (32 / 9) false)
              (Tree.witness (-32 / 3) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-25 / 192) true)
                  (Tree.witness (51 / 64) false))
                (Tree.witness (-29 / 192) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 19) true)
                    (Tree.witness (-143 / 192) true))
                  (Tree.witness (51 / 64) false))
                (Tree.split
                  (Tree.witness (-25 / 192) true)
                  (Tree.witness (-192 / 19) true))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-35 / 48) true)
                  (Tree.split
                    (Tree.witness (192 / 53) false)
                    (Tree.witness (77 / 96) false)))
                (Tree.split
                  (Tree.witness (-7 / 48) true)
                  (Tree.witness (24 / 7) false)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-73 / 96) true)
                  (Tree.split
                    (Tree.witness (192 / 55) false)
                    (Tree.witness (-47 / 64) true)))
                (Tree.split
                  (Tree.witness (-145 / 192) true)
                  (Tree.split
                    (Tree.witness (-32 / 3) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-5 / 32) true)
                        (Tree.witness (-3 / 4) true))
                      (Tree.witness (-145 / 192) true))))))))
        (Tree.witness (32 / 9) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-32 / 3) true)
          (Tree.witness (-25 / 192) true))
        (Tree.witness (192 / 55) false))))

private theorem cover3LLRRLRLLLRLRRLLR : Exterior true false false (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound true false false (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) 1 cover3LLRRLRLLLRLRRLLRTree (by decide +kernel)


private theorem cover3LLRRLRLLLRLRRLL : Exterior true false false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) 0 = (⟨(-1 / 2), (-3 / 8), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) 0 = (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) 0 (hl.symm ▸ cover3LLRRLRLLLRLRRLLL) (hr.symm ▸ cover3LLRRLRLLLRLRRLLR)

private def cover3LLRRLRLLLRLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-35 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-5 / 32) true)
          (Tree.witness (145 / 192) false))
        (Tree.witness (-17 / 96) true)))
    (Tree.split
      (Tree.witness (-31 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-11 / 64) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-49 / 64) true)
                    (Tree.witness (49 / 64) false))
                  (Tree.witness (-1 / 6) true)))
              (Tree.split
                (Tree.witness (-31 / 192) true)
                (Tree.witness (-3 / 4) true)))
            (Tree.witness (-17 / 96) true))
          (Tree.witness (25 / 32) false))
        (Tree.witness (-31 / 192) true))))

private theorem cover3LLRRLRLLLRLRRLR : Exterior true false false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 0 cover3LLRRLRLLLRLRRLRTree (by decide +kernel)


private theorem cover3LLRRLRLLLRLRRL : Exterior true false false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) 4 = (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) 4 = (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) 4 (hl.symm ▸ cover3LLRRLRLLLRLRRLL) (hr.symm ▸ cover3LLRRLRLLLRLRRLR)

private def cover3LLRRLRLLLRLRRRTree : Tree :=
  (Tree.split
    (Tree.witness (48 / 13) false)
    (Tree.split
      (Tree.witness (3 / 4) false)
      (Tree.split
        (Tree.witness (49 / 64) false)
        (Tree.split
          (Tree.witness (139 / 192) false)
          (Tree.witness (192 / 61) false)))))

private theorem cover3LLRRLRLLLRLRRR : Exterior true false false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) 4 cover3LLRRLRLLLRLRRRTree (by decide +kernel)


private theorem cover3LLRRLRLLLRLRR : Exterior true false false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 = (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 = (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 (hl.symm ▸ cover3LLRRLRLLLRLRRL) (hr.symm ▸ cover3LLRRLRLLLRLRRR)


private theorem cover3LLRRLRLLLRLR : Exterior true false false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 = (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 = (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 (hl.symm ▸ cover3LLRRLRLLLRLRL) (hr.symm ▸ cover3LLRRLRLLLRLRR)


private theorem cover3LLRRLRLLLRL : Exterior true false false (⟨(-1 / 2), (-1 / 4), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 = (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 = (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (-1 / 4), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 (hl.symm ▸ cover3LLRRLRLLLRLL) (hr.symm ▸ cover3LLRRLRLLLRLR)

private def cover3LLRRLRLLLRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (51 / 64) false)
        (Tree.split
          (Tree.split
            (Tree.witness (4) false)
            (Tree.split
              (Tree.witness (-9 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (37 / 48) false)
                  (Tree.witness (-5 / 32) true))
                (Tree.split
                  (Tree.witness (151 / 192) false)
                  (Tree.witness (-7 / 48) true)))))
          (Tree.witness (19 / 24) false)))
      (Tree.split
        (Tree.witness (79 / 96) false)
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 25) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (37 / 48) false)
                  (Tree.witness (-29 / 192) true))
                (Tree.split
                  (Tree.witness (25 / 32) false)
                  (Tree.split
                    (Tree.witness (-9 / 64) true)
                    (Tree.witness (149 / 192) false))))
              (Tree.split
                (Tree.split
                  (Tree.witness (155 / 192) false)
                  (Tree.witness (3 / 16) false))
                (Tree.witness (3 / 16) false))))
          (Tree.witness (96 / 25) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (3 / 16) false)
          (Tree.witness (19 / 24) false))
        (Tree.split
          (Tree.witness (3 / 16) false)
          (Tree.witness (4) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (35 / 192) false)
          (Tree.split
            (Tree.witness (48 / 11) false)
            (Tree.witness (37 / 48) false)))
        (Tree.split
          (Tree.witness (35 / 192) false)
          (Tree.witness (192 / 49) false)))))

private theorem cover3LLRRLRLLLRRLLLL : Exterior true false false (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) 0 cover3LLRRLRLLLRRLLLLTree (by decide +kernel)

private def cover3LLRRLRLLLRRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (149 / 192) false)
      (Tree.split
        (Tree.witness (143 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1 / 6) true)
              (Tree.split
                (Tree.witness (-31 / 192) true)
                (Tree.split
                  (Tree.witness (49 / 64) false)
                  (Tree.witness (-1 / 6) true))))
            (Tree.witness (-3 / 16) true))
          (Tree.witness (139 / 192) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (151 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1 / 6) true)
                (Tree.witness (17 / 96) false))
              (Tree.witness (-3 / 4) true))
            (Tree.witness (-17 / 96) true))
          (Tree.witness (145 / 192) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (1 / 6) false)
            (Tree.split
              (Tree.witness (47 / 64) false)
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (47 / 64) false))
        (Tree.split
          (Tree.witness (-143 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (3 / 4) false)
              (Tree.witness (31 / 192) false))
            (Tree.witness (47 / 64) false))))))

private theorem cover3LLRRLRLLLRRLLLR : Exterior true false false (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 0 cover3LLRRLRLLLRRLLLRTree (by decide +kernel)


private theorem cover3LLRRLRLLLRRLLL : Exterior true false false (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) 4 = (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) 4 = (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) 4 (hl.symm ▸ cover3LLRRLRLLLRRLLLL) (hr.symm ▸ cover3LLRRLRLLLRRLLLR)

private def cover3LLRRLRLLLRRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (192 / 49) false)
    (Tree.witness (137 / 192) false))

private theorem cover3LLRRLRLLLRRLLR : Exterior true false false (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) 4 cover3LLRRLRLLLRRLLRTree (by decide +kernel)


private theorem cover3LLRRLRLLLRRLL : Exterior true false false (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 = (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 = (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 (hl.symm ▸ cover3LLRRLRLLLRRLLL) (hr.symm ▸ cover3LLRRLRLLLRRLLR)

private def cover3LLRRLRLLLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (5 / 24) false)
                (Tree.witness (-31 / 192) true))
              (Tree.witness (96 / 25) false))
            (Tree.witness (-9 / 64) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (13 / 64) false)
                (Tree.split
                  (Tree.witness (-5 / 32) true)
                  (Tree.witness (35 / 192) false)))
              (Tree.witness (64 / 17) false))
            (Tree.split
              (Tree.witness (-9 / 64) true)
              (Tree.witness (48 / 13) false))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (35 / 192) false)
              (Tree.witness (192 / 49) false))
            (Tree.witness (35 / 192) false))
          (Tree.witness (37 / 192) false)))
      (Tree.split
        (Tree.witness (-11 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1 / 6) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-17 / 96) true)
                  (Tree.witness (17 / 96) false))
                (Tree.witness (-19 / 96) true)))
            (Tree.witness (-3 / 16) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (31 / 192) false)
                (Tree.witness (-51 / 64) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (64 / 19) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (1 / 6) false)
                        (Tree.witness (143 / 192) false))
                      (Tree.witness (-11 / 64) true)))
                  (Tree.witness (31 / 192) false))
                (Tree.witness (-17 / 96) true)))
            (Tree.witness (-1 / 6) true)))))
    (Tree.split
      (Tree.witness (96 / 25) false)
      (Tree.split
        (Tree.split
          (Tree.witness (3 / 4) false)
          (Tree.split
            (Tree.witness (137 / 192) false)
            (Tree.witness (192 / 59) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (71 / 96) false)
            (Tree.witness (192 / 59) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 17) false)
                (Tree.witness (137 / 192) false))
              (Tree.witness (17 / 24) false))
            (Tree.witness (96 / 29) false))))))

private theorem cover3LLRRLRLLLRRLR : Exterior true false false (⟨(-1 / 4), (0), (-1), (-3 / 4), (1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 4), (0), (-1), (-3 / 4), (1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 cover3LLRRLRLLLRRLRTree (by decide +kernel)


private theorem cover3LLRRLRLLLRRL : Exterior true false false (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 = (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 = (⟨(-1 / 4), (0), (-1), (-3 / 4), (1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 (hl.symm ▸ cover3LLRRLRLLLRRLL) (hr.symm ▸ cover3LLRRLRLLLRRLR)

private def cover3LLRRLRLLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (27 / 32) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (64 / 17) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-137 / 192) true)
                        (Tree.witness (77 / 96) false))
                      (Tree.witness (48 / 13) false)))
                  (Tree.witness (37 / 192) false))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (19 / 24) false)
                      (Tree.split
                        (Tree.witness (37 / 192) false)
                        (Tree.witness (151 / 192) false)))
                    (Tree.split
                      (Tree.witness (77 / 96) false)
                      (Tree.split
                        (Tree.witness (-3 / 4) true)
                        (Tree.witness (77 / 96) false))))
                  (Tree.witness (35 / 192) false)))
              (Tree.witness (192 / 53) false)))
          (Tree.split
            (Tree.witness (163 / 192) false)
            (Tree.split
              (Tree.witness (-11 / 16) true)
              (Tree.split
                (Tree.witness (96 / 25) false)
                (Tree.witness (155 / 192) false)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-137 / 192) true)
              (Tree.split
                (Tree.witness (192 / 47) false)
                (Tree.witness (19 / 24) false)))
            (Tree.split
              (Tree.witness (-23 / 32) true)
              (Tree.witness (64 / 17) false)))
          (Tree.witness (-45 / 64) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (73 / 96) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (145 / 192) false)
                      (Tree.witness (-1 / 6) true))
                    (Tree.witness (-47 / 64) true))
                  (Tree.witness (-3 / 4) true))
                (Tree.split
                  (Tree.witness (-17 / 96) true)
                  (Tree.witness (-149 / 192) true)))
              (Tree.witness (143 / 192) false)))
          (Tree.split
            (Tree.witness (149 / 192) false)
            (Tree.split
              (Tree.witness (-73 / 96) true)
              (Tree.witness (73 / 96) false))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-73 / 96) true)
              (Tree.witness (3 / 4) false))
            (Tree.split
              (Tree.witness (-25 / 32) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (49 / 64) false)
                    (Tree.witness (-47 / 64) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.split
                  (Tree.witness (47 / 64) false)
                  (Tree.witness (15679283 / 100000000) false)))))
          (Tree.witness (-71 / 96) true))))
    (Tree.split
      (Tree.witness (192 / 55) false)
      (Tree.witness (73 / 96) false)))

private theorem cover3LLRRLRLLLRRRL : Exterior true false false (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 cover3LLRRLRLLLRRRLTree (by decide +kernel)

private def cover3LLRRLRLLLRRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (19 / 96) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-7 / 48) true)
                    (Tree.witness (32 / 9) false))
                  (Tree.witness (-31 / 192) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-143 / 192) true)
                    (Tree.witness (192 / 55) false))
                  (Tree.witness (-9 / 64) true)))
              (Tree.witness (17 / 96) false)))
          (Tree.witness (48 / 13) false))
        (Tree.split
          (Tree.witness (35 / 192) false)
          (Tree.witness (192 / 53) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (13 / 64) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-139 / 192) true)
                  (Tree.witness (35 / 192) false))
                (Tree.witness (-3 / 4) true))
              (Tree.witness (-73 / 96) true)))
          (Tree.witness (32 / 9) false))
        (Tree.split
          (Tree.witness (35 / 192) false)
          (Tree.witness (192 / 55) false))))
    (Tree.witness (3 / 16) false))

private theorem cover3LLRRLRLLLRRRRLL : Exterior true false false (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) 0 cover3LLRRLRLLLRRRRLLTree (by decide +kernel)

private def cover3LLRRLRLLLRRRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1 / 6) true)
            (Tree.witness (17 / 96) false))
          (Tree.witness (-3 / 16) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-11 / 64) true)
              (Tree.split
                (Tree.witness (3 / 4) false)
                (Tree.witness (-11 / 64) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (37 / 48) false)
                (Tree.witness (-11 / 64) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (35 / 192) false)
                    (Tree.witness (-3 / 4) true))
                  (Tree.witness (71 / 96) false))
                (Tree.split
                  (Tree.witness (-31 / 192) true)
                  (Tree.witness (192 / 55) false)))))
          (Tree.witness (-37 / 192) true)))
      (Tree.witness (-17 / 96) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-49 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (73 / 96) false)
                (Tree.split
                  (Tree.witness (-31 / 192) true)
                  (Tree.witness (73 / 96) false)))
              (Tree.split
                (Tree.witness (37 / 48) false)
                (Tree.split
                  (Tree.witness (-71 / 96) true)
                  (Tree.witness (37 / 48) false))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-37 / 48) true)
                  (Tree.witness (3 / 4) false))
                (Tree.split
                  (Tree.witness (-49 / 64) true)
                  (Tree.witness (24 / 7) false)))
              (Tree.witness (-143 / 192) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-3 / 16) true)
              (Tree.split
                (Tree.witness (47 / 64) false)
                (Tree.witness (-35 / 192) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (3 / 4) false)
                (Tree.witness (-3 / 16) true))
              (Tree.witness (-19 / 24) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (11 / 64) false)
          (Tree.witness (-77 / 96) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-11 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-31 / 192) true)
                  (Tree.witness (64 / 19) false))
                (Tree.witness (-11 / 64) true)))
            (Tree.witness (17 / 96) false))
          (Tree.witness (-3 / 16) true)))))

private theorem cover3LLRRLRLLLRRRRLRL : Exterior true false false (⟨(-1 / 4), (-1 / 8), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 4), (-1 / 8), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 1 cover3LLRRLRLLLRRRRLRLTree (by decide +kernel)

private def cover3LLRRLRLLLRRRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-145 / 192) true)
                  (Tree.witness (73 / 96) false))
                (Tree.witness (31 / 192) false))
              (Tree.witness (1 / 6) false))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-3 / 16) true)
              (Tree.witness (-149 / 192) true))
            (Tree.witness (15679283 / 100000000) false))))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-3 / 16) true))))
    (Tree.split
      (Tree.witness (-49 / 64) true)
      (Tree.witness (15679283 / 100000000) false)))

private theorem cover3LLRRLRLLLRRRRLRR : Exterior true false false (⟨(-1 / 8), (0), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 8), (0), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 1 cover3LLRRLRLLLRRRRLRRTree (by decide +kernel)


private theorem cover3LLRRLRLLLRRRRLR : Exterior true false false (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 0 = (⟨(-1 / 4), (-1 / 8), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 0 = (⟨(-1 / 8), (0), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 0 (hl.symm ▸ cover3LLRRLRLLLRRRRLRL) (hr.symm ▸ cover3LLRRLRLLLRRRRLRR)


private theorem cover3LLRRLRLLLRRRRL : Exterior true false false (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) 4 = (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) 4 = (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) 4 (hl.symm ▸ cover3LLRRLRLLLRRRRLL) (hr.symm ▸ cover3LLRRLRLLLRRRRLR)

private def cover3LLRRLRLLLRRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (48 / 13) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (71 / 96) false)
          (Tree.witness (16 / 5) false))
        (Tree.split
          (Tree.witness (73 / 96) false)
          (Tree.witness (96 / 31) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 53) false)
              (Tree.split
                (Tree.witness (23 / 32) false)
                (Tree.witness (16 / 5) false)))
            (Tree.witness (143 / 192) false))
          (Tree.witness (192 / 59) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 55) false)
              (Tree.split
                (Tree.witness (3 / 4) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-49 / 64) true)
                    (Tree.witness (16 / 5) false))
                  (Tree.witness (-51 / 64) true))))
            (Tree.witness (64 / 19) false))
          (Tree.witness (96 / 31) false)))))

private theorem cover3LLRRLRLLLRRRRR : Exterior true false false (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) 4 cover3LLRRLRLLLRRRRRTree (by decide +kernel)


private theorem cover3LLRRLRLLLRRRR : Exterior true false false (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 = (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 = (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 (hl.symm ▸ cover3LLRRLRLLLRRRRL) (hr.symm ▸ cover3LLRRLRLLLRRRRR)


private theorem cover3LLRRLRLLLRRR : Exterior true false false (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 = (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 = (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 (hl.symm ▸ cover3LLRRLRLLLRRRL) (hr.symm ▸ cover3LLRRLRLLLRRRR)


private theorem cover3LLRRLRLLLRR : Exterior true false false (⟨(-1 / 4), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 = (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 = (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 4), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 (hl.symm ▸ cover3LLRRLRLLLRRL) (hr.symm ▸ cover3LLRRLRLLLRRR)


private theorem cover3LLRRLRLLLR : Exterior true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 = (⟨(-1 / 2), (-1 / 4), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 = (⟨(-1 / 4), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 (hl.symm ▸ cover3LLRRLRLLLRL) (hr.symm ▸ cover3LLRRLRLLLRR)


private theorem cover3LLRRLRLLL : Exterior true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover3LLRRLRLLLL) (hr.symm ▸ cover3LLRRLRLLLR)

private def cover3LLRRLRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (96 / 25) false)
    (Tree.split
      (Tree.split
        (Tree.witness (143 / 192) false)
        (Tree.split
          (Tree.witness (45 / 64) false)
          (Tree.witness (24 / 7) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (139 / 192) false)
          (Tree.witness (192 / 55) false))
        (Tree.split
          (Tree.split
            (Tree.witness (25 / 32) false)
            (Tree.witness (139 / 192) false))
          (Tree.witness (24 / 7) false)))))

private theorem cover3LLRRLRLLR : Exterior true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) 4 cover3LLRRLRLLRTree (by decide +kernel)


private theorem cover3LLRRLRLL : Exterior true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover3LLRRLRLLL) (hr.symm ▸ cover3LLRRLRLLR)

private def cover3LLRRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 9) false)
            (Tree.split
              (Tree.witness (-25 / 192) true)
              (Tree.witness (-96 / 7) true)))
          (Tree.witness (-96 / 7) true))
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 9) false)
            (Tree.witness (43 / 192) false))
          (Tree.split
            (Tree.split
              (Tree.witness (7 / 32) false)
              (Tree.witness (-192 / 11) true))
            (Tree.witness (11 / 48) false))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-17 / 96) true)
              (Tree.witness (64 / 21) false))
            (Tree.witness (-19 / 96) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-13 / 96) true)
                  (Tree.split
                    (Tree.witness (-5 / 32) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-9 / 64) true)
                        (Tree.witness (-96 / 7) true))
                      (Tree.witness (-31 / 192) true))))
                (Tree.witness (-3 / 16) true))
              (Tree.witness (64 / 21) false))
            (Tree.split
              (Tree.witness (-35 / 192) true)
              (Tree.witness (32 / 11) false))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (37 / 192) false)
                (Tree.witness (-37 / 192) true))
              (Tree.split
                (Tree.witness (192 / 53) false)
                (Tree.split
                  (Tree.witness (-13 / 64) true)
                  (Tree.witness (3) false))))
            (Tree.split
              (Tree.witness (-35 / 192) true)
              (Tree.split
                (Tree.witness (24 / 7) false)
                (Tree.witness (-43 / 192) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (35 / 192) false)
                (Tree.split
                  (Tree.witness (-17 / 96) true)
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (3) false))
            (Tree.split
              (Tree.witness (31 / 192) false)
              (Tree.split
                (Tree.witness (37 / 192) false)
                (Tree.split
                  (Tree.witness (-5 / 24) true)
                  (Tree.witness (15679283 / 100000000) false))))))))
    (Tree.witness (96 / 31) false))

private theorem cover3LLRRLRLR : Exterior true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) 3 cover3LLRRLRLRTree (by decide +kernel)


private theorem cover3LLRRLRL : Exterior true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover3LLRRLRLL) (hr.symm ▸ cover3LLRRLRLR)

public theorem cover3LLRRLRL_checked : Exterior true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) := cover3LLRRLRL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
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
              (Tree.witness (-50000000 / 38852541) false))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.witness (-192 / 149) false)
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.witness (-50000000 / 38852541) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLLL : Exterior false true false (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-789 / 2048), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-789 / 2048), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-192 / 149) false)))))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-50000000 / 38852541) false))))))
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 149) false)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-192 / 149) false))
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-192 / 149) false)
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.split
                        (Tree.witness (-192 / 149) false)
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-192 / 149) false))))))
          (Tree.witness (-50000000 / 38852541) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-192 / 149) false))))
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-192 / 149) false)
              (Tree.witness (-1638027 / 6250000) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLLRLL : Exterior false true false (⟨(-23 / 128), (-367 / 2048), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (591 / 1024), (1183 / 2048), (131 / 512), (263 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-367 / 2048), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (591 / 1024), (1183 / 2048), (131 / 512), (263 / 1024)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLLRLRTree : Tree :=
  (Tree.split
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
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (-50000000 / 38852541) false)))))
            (Tree.witness (-192 / 149) false))
          (Tree.witness (-50000000 / 38852541) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (-50000000 / 38852541) false)))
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
              (Tree.witness (-1638027 / 6250000) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLLRLR : Exterior false true false (⟨(-23 / 128), (-367 / 2048), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (1183 / 2048), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-367 / 2048), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (1183 / 2048), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLLRL : Exterior false true false (⟨(-23 / 128), (-367 / 2048), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-367 / 2048), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 3 = (⟨(-23 / 128), (-367 / 2048), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (591 / 1024), (1183 / 2048), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-367 / 2048), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 3 = (⟨(-23 / 128), (-367 / 2048), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (1183 / 2048), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-367 / 2048), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLLRRTree : Tree :=
  (Tree.witness (-192 / 149) false)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLLRR : Exterior false true false (⟨(-23 / 128), (-367 / 2048), (-789 / 2048), (-197 / 512), (1051 / 2048), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-367 / 2048), (-789 / 2048), (-197 / 512), (1051 / 2048), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLLR : Exterior false true false (⟨(-23 / 128), (-367 / 2048), (-789 / 2048), (-197 / 512), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-367 / 2048), (-789 / 2048), (-197 / 512), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 2 = (⟨(-23 / 128), (-367 / 2048), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-367 / 2048), (-789 / 2048), (-197 / 512), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 2 = (⟨(-23 / 128), (-367 / 2048), (-789 / 2048), (-197 / 512), (1051 / 2048), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-367 / 2048), (-789 / 2048), (-197 / 512), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLL : Exterior false true false (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 1 = (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-789 / 2048), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 1 = (⟨(-23 / 128), (-367 / 2048), (-789 / 2048), (-197 / 512), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-192 / 149) false)))
            (Tree.split
              (Tree.split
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
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-192 / 149) false))))
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.split
              (Tree.witness (5 / 32) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (-60607241 / 100000000) true)))
                    (Tree.witness (5 / 32) false)))
                (Tree.witness (15679283 / 100000000) false)))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-50000000 / 38852541) false)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 149) false)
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
                  (Tree.witness (-1638027 / 6250000) true)))))))
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRL : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRRLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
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
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 149) false)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-50000000 / 38852541) false)))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.witness (-1638027 / 6250000) true)))))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true)))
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
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true)))))
        (Tree.witness (5 / 32) false))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRRLLLLLL : Exterior false true false (⟨(-367 / 2048), (-733 / 4096), (-789 / 2048), (-1577 / 4096), (525 / 1024), (2101 / 4096), (591 / 1024), (1183 / 2048), (131 / 512), (525 / 2048)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-733 / 4096), (-789 / 2048), (-1577 / 4096), (525 / 1024), (2101 / 4096), (591 / 1024), (1183 / 2048), (131 / 512), (525 / 2048)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRRLLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRRLLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.witness (-192 / 149) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-50000000 / 38852541) false))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRRLLLLLR : Exterior false true false (⟨(-367 / 2048), (-733 / 4096), (-789 / 2048), (-1577 / 4096), (2101 / 4096), (1051 / 2048), (591 / 1024), (1183 / 2048), (131 / 512), (525 / 2048)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-733 / 4096), (-789 / 2048), (-1577 / 4096), (2101 / 4096), (1051 / 2048), (591 / 1024), (1183 / 2048), (131 / 512), (525 / 2048)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRRLLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRRLLLLL : Exterior false true false (⟨(-367 / 2048), (-733 / 4096), (-789 / 2048), (-1577 / 4096), (525 / 1024), (1051 / 2048), (591 / 1024), (1183 / 2048), (131 / 512), (525 / 2048)⟩ : Box) := by
  have hl : left (⟨(-367 / 2048), (-733 / 4096), (-789 / 2048), (-1577 / 4096), (525 / 1024), (1051 / 2048), (591 / 1024), (1183 / 2048), (131 / 512), (525 / 2048)⟩ : Box) 2 = (⟨(-367 / 2048), (-733 / 4096), (-789 / 2048), (-1577 / 4096), (525 / 1024), (2101 / 4096), (591 / 1024), (1183 / 2048), (131 / 512), (525 / 2048)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-367 / 2048), (-733 / 4096), (-789 / 2048), (-1577 / 4096), (525 / 1024), (1051 / 2048), (591 / 1024), (1183 / 2048), (131 / 512), (525 / 2048)⟩ : Box) 2 = (⟨(-367 / 2048), (-733 / 4096), (-789 / 2048), (-1577 / 4096), (2101 / 4096), (1051 / 2048), (591 / 1024), (1183 / 2048), (131 / 512), (525 / 2048)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-367 / 2048), (-733 / 4096), (-789 / 2048), (-1577 / 4096), (525 / 1024), (1051 / 2048), (591 / 1024), (1183 / 2048), (131 / 512), (525 / 2048)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRRLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRRLLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRRLLLLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-60607241 / 100000000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true))))))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRRLLLLRLL : Exterior false true false (⟨(-367 / 2048), (-733 / 4096), (-1577 / 4096), (-197 / 512), (525 / 1024), (2101 / 4096), (591 / 1024), (2365 / 4096), (131 / 512), (525 / 2048)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-733 / 4096), (-1577 / 4096), (-197 / 512), (525 / 1024), (2101 / 4096), (591 / 1024), (2365 / 4096), (131 / 512), (525 / 2048)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRRLLLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRRLLLLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (15679283 / 100000000) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (5 / 32) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-50000000 / 38852541) false)))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-60607241 / 100000000) true)))))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (5 / 32) false)))))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (25000000 / 5300587) true)))))))
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRRLLLLRLR : Exterior false true false (⟨(-367 / 2048), (-733 / 4096), (-1577 / 4096), (-197 / 512), (525 / 1024), (2101 / 4096), (2365 / 4096), (1183 / 2048), (131 / 512), (525 / 2048)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-733 / 4096), (-1577 / 4096), (-197 / 512), (525 / 1024), (2101 / 4096), (2365 / 4096), (1183 / 2048), (131 / 512), (525 / 2048)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRRLLLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRRLLLLRL : Exterior false true false (⟨(-367 / 2048), (-733 / 4096), (-1577 / 4096), (-197 / 512), (525 / 1024), (2101 / 4096), (591 / 1024), (1183 / 2048), (131 / 512), (525 / 2048)⟩ : Box) := by
  have hl : left (⟨(-367 / 2048), (-733 / 4096), (-1577 / 4096), (-197 / 512), (525 / 1024), (2101 / 4096), (591 / 1024), (1183 / 2048), (131 / 512), (525 / 2048)⟩ : Box) 3 = (⟨(-367 / 2048), (-733 / 4096), (-1577 / 4096), (-197 / 512), (525 / 1024), (2101 / 4096), (591 / 1024), (2365 / 4096), (131 / 512), (525 / 2048)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-367 / 2048), (-733 / 4096), (-1577 / 4096), (-197 / 512), (525 / 1024), (2101 / 4096), (591 / 1024), (1183 / 2048), (131 / 512), (525 / 2048)⟩ : Box) 3 = (⟨(-367 / 2048), (-733 / 4096), (-1577 / 4096), (-197 / 512), (525 / 1024), (2101 / 4096), (2365 / 4096), (1183 / 2048), (131 / 512), (525 / 2048)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-367 / 2048), (-733 / 4096), (-1577 / 4096), (-197 / 512), (525 / 1024), (2101 / 4096), (591 / 1024), (1183 / 2048), (131 / 512), (525 / 2048)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRRLLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRRLLLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRRLLLLRRTree : Tree :=
  (Tree.split
    (Tree.witness (-60607241 / 100000000) true)
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRRLLLLRR : Exterior false true false (⟨(-367 / 2048), (-733 / 4096), (-1577 / 4096), (-197 / 512), (2101 / 4096), (1051 / 2048), (591 / 1024), (1183 / 2048), (131 / 512), (525 / 2048)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-733 / 4096), (-1577 / 4096), (-197 / 512), (2101 / 4096), (1051 / 2048), (591 / 1024), (1183 / 2048), (131 / 512), (525 / 2048)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRRLLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRRLLLLR : Exterior false true false (⟨(-367 / 2048), (-733 / 4096), (-1577 / 4096), (-197 / 512), (525 / 1024), (1051 / 2048), (591 / 1024), (1183 / 2048), (131 / 512), (525 / 2048)⟩ : Box) := by
  have hl : left (⟨(-367 / 2048), (-733 / 4096), (-1577 / 4096), (-197 / 512), (525 / 1024), (1051 / 2048), (591 / 1024), (1183 / 2048), (131 / 512), (525 / 2048)⟩ : Box) 2 = (⟨(-367 / 2048), (-733 / 4096), (-1577 / 4096), (-197 / 512), (525 / 1024), (2101 / 4096), (591 / 1024), (1183 / 2048), (131 / 512), (525 / 2048)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-367 / 2048), (-733 / 4096), (-1577 / 4096), (-197 / 512), (525 / 1024), (1051 / 2048), (591 / 1024), (1183 / 2048), (131 / 512), (525 / 2048)⟩ : Box) 2 = (⟨(-367 / 2048), (-733 / 4096), (-1577 / 4096), (-197 / 512), (2101 / 4096), (1051 / 2048), (591 / 1024), (1183 / 2048), (131 / 512), (525 / 2048)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-367 / 2048), (-733 / 4096), (-1577 / 4096), (-197 / 512), (525 / 1024), (1051 / 2048), (591 / 1024), (1183 / 2048), (131 / 512), (525 / 2048)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRRLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRRLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRRLLLL : Exterior false true false (⟨(-367 / 2048), (-733 / 4096), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (591 / 1024), (1183 / 2048), (131 / 512), (525 / 2048)⟩ : Box) := by
  have hl : left (⟨(-367 / 2048), (-733 / 4096), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (591 / 1024), (1183 / 2048), (131 / 512), (525 / 2048)⟩ : Box) 1 = (⟨(-367 / 2048), (-733 / 4096), (-789 / 2048), (-1577 / 4096), (525 / 1024), (1051 / 2048), (591 / 1024), (1183 / 2048), (131 / 512), (525 / 2048)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-367 / 2048), (-733 / 4096), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (591 / 1024), (1183 / 2048), (131 / 512), (525 / 2048)⟩ : Box) 1 = (⟨(-367 / 2048), (-733 / 4096), (-1577 / 4096), (-197 / 512), (525 / 1024), (1051 / 2048), (591 / 1024), (1183 / 2048), (131 / 512), (525 / 2048)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-367 / 2048), (-733 / 4096), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (591 / 1024), (1183 / 2048), (131 / 512), (525 / 2048)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRRLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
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
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (5 / 32) false)))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRRLLLR : Exterior false true false (⟨(-733 / 4096), (-183 / 1024), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (591 / 1024), (1183 / 2048), (131 / 512), (525 / 2048)⟩ : Box) :=
  check_sound false true false (⟨(-733 / 4096), (-183 / 1024), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (591 / 1024), (1183 / 2048), (131 / 512), (525 / 2048)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRRLLL : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (591 / 1024), (1183 / 2048), (131 / 512), (525 / 2048)⟩ : Box) := by
  have hl : left (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (591 / 1024), (1183 / 2048), (131 / 512), (525 / 2048)⟩ : Box) 0 = (⟨(-367 / 2048), (-733 / 4096), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (591 / 1024), (1183 / 2048), (131 / 512), (525 / 2048)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (591 / 1024), (1183 / 2048), (131 / 512), (525 / 2048)⟩ : Box) 0 = (⟨(-733 / 4096), (-183 / 1024), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (591 / 1024), (1183 / 2048), (131 / 512), (525 / 2048)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (591 / 1024), (1183 / 2048), (131 / 512), (525 / 2048)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRRLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRRLLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (25000000 / 5300587) true))))))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-192 / 149) false)))
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-192 / 149) false))))
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-192 / 149) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.witness (-192 / 149) false)
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (-192 / 149) false)))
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
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRRLLRL : Exterior false true false (⟨(-367 / 2048), (-733 / 4096), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (591 / 1024), (1183 / 2048), (525 / 2048), (263 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-733 / 4096), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (591 / 1024), (1183 / 2048), (525 / 2048), (263 / 1024)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true)))))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-1638027 / 6250000) true))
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
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRRLLRR : Exterior false true false (⟨(-733 / 4096), (-183 / 1024), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (591 / 1024), (1183 / 2048), (525 / 2048), (263 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-733 / 4096), (-183 / 1024), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (591 / 1024), (1183 / 2048), (525 / 2048), (263 / 1024)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRRLLR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (591 / 1024), (1183 / 2048), (525 / 2048), (263 / 1024)⟩ : Box) := by
  have hl : left (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (591 / 1024), (1183 / 2048), (525 / 2048), (263 / 1024)⟩ : Box) 0 = (⟨(-367 / 2048), (-733 / 4096), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (591 / 1024), (1183 / 2048), (525 / 2048), (263 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (591 / 1024), (1183 / 2048), (525 / 2048), (263 / 1024)⟩ : Box) 0 = (⟨(-733 / 4096), (-183 / 1024), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (591 / 1024), (1183 / 2048), (525 / 2048), (263 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (591 / 1024), (1183 / 2048), (525 / 2048), (263 / 1024)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRRLL : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (591 / 1024), (1183 / 2048), (131 / 512), (263 / 1024)⟩ : Box) := by
  have hl : left (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (591 / 1024), (1183 / 2048), (131 / 512), (263 / 1024)⟩ : Box) 4 = (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (591 / 1024), (1183 / 2048), (131 / 512), (525 / 2048)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (591 / 1024), (1183 / 2048), (131 / 512), (263 / 1024)⟩ : Box) 4 = (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (591 / 1024), (1183 / 2048), (525 / 2048), (263 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (591 / 1024), (1183 / 2048), (131 / 512), (263 / 1024)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-192 / 149) false))
      (Tree.split
        (Tree.witness (5 / 32) false)
        (Tree.witness (-192 / 149) false)))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRRLRL : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (1183 / 2048), (37 / 64), (131 / 512), (525 / 2048)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (1183 / 2048), (37 / 64), (131 / 512), (525 / 2048)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRRLRRLTree : Tree :=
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
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (15679283 / 100000000) false)))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (5 / 32) false)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 149) false)
                    (Tree.witness (-1638027 / 6250000) true))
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
                  (Tree.witness (-192 / 149) false)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (-50000000 / 38852541) false))
                        (Tree.witness (-60607241 / 100000000) true))
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-60607241 / 100000000) true)))
                  (Tree.witness (-192 / 149) false)))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 149) false)
            (Tree.witness (5 / 32) false))
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRRLRRL : Exterior false true false (⟨(-367 / 2048), (-733 / 4096), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (1183 / 2048), (37 / 64), (525 / 2048), (263 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-733 / 4096), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (1183 / 2048), (37 / 64), (525 / 2048), (263 / 1024)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRRLRRRTree : Tree :=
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
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRRLRRR : Exterior false true false (⟨(-733 / 4096), (-183 / 1024), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (1183 / 2048), (37 / 64), (525 / 2048), (263 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-733 / 4096), (-183 / 1024), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (1183 / 2048), (37 / 64), (525 / 2048), (263 / 1024)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRRLRR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (1183 / 2048), (37 / 64), (525 / 2048), (263 / 1024)⟩ : Box) := by
  have hl : left (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (1183 / 2048), (37 / 64), (525 / 2048), (263 / 1024)⟩ : Box) 0 = (⟨(-367 / 2048), (-733 / 4096), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (1183 / 2048), (37 / 64), (525 / 2048), (263 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (1183 / 2048), (37 / 64), (525 / 2048), (263 / 1024)⟩ : Box) 0 = (⟨(-733 / 4096), (-183 / 1024), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (1183 / 2048), (37 / 64), (525 / 2048), (263 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (1183 / 2048), (37 / 64), (525 / 2048), (263 / 1024)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRRLR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (1183 / 2048), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) := by
  have hl : left (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (1183 / 2048), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 4 = (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (1183 / 2048), (37 / 64), (131 / 512), (525 / 2048)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (1183 / 2048), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 4 = (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (1183 / 2048), (37 / 64), (525 / 2048), (263 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (1183 / 2048), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRRL : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) := by
  have hl : left (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 3 = (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (591 / 1024), (1183 / 2048), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 3 = (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (1183 / 2048), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.split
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
            (Tree.split
              (Tree.witness (-192 / 149) false)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true)))))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-192 / 149) false))))))
          (Tree.witness (-50000000 / 38852541) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (-1638027 / 6250000) true))))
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
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-60607241 / 100000000) true)))))
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRRRL : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (1051 / 2048), (263 / 512), (591 / 1024), (1183 / 2048), (131 / 512), (263 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (1051 / 2048), (263 / 512), (591 / 1024), (1183 / 2048), (131 / 512), (263 / 1024)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (-50000000 / 38852541) false)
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
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-50000000 / 38852541) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.witness (5 / 32) false))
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
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-192 / 149) false)))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-60607241 / 100000000) true))))))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (-192 / 149) false))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRRRR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (1051 / 2048), (263 / 512), (1183 / 2048), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (1051 / 2048), (263 / 512), (1183 / 2048), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRRR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (1051 / 2048), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) := by
  have hl : left (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (1051 / 2048), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 3 = (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (1051 / 2048), (263 / 512), (591 / 1024), (1183 / 2048), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (1051 / 2048), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 3 = (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (1051 / 2048), (263 / 512), (1183 / 2048), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (1051 / 2048), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) := by
  have hl : left (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 2 = (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 2 = (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (1051 / 2048), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) := by
  have hl : left (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 1 = (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 1 = (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 0 = (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 0 = (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRRR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRR_checked : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRR
private def cover5RRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-2 / 3) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (-71 / 96) true))
          (Tree.witness (-25 / 32) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 25) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-17 / 24) true)
                  (Tree.witness (-24 / 5) false))
                (Tree.witness (-24 / 5) false))
              (Tree.witness (-24 / 5) false)))
          (Tree.witness (-11 / 16) true))))
    (Tree.split
      (Tree.witness (-43 / 64) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (-96 / 25) false)
                    (Tree.witness (-60607241 / 100000000) true)))))
            (Tree.witness (-79 / 96) true))
          (Tree.witness (-7 / 8) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-4) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-41 / 64) true)
                  (Tree.witness (-96 / 23) false))
                (Tree.witness (-192 / 47) false)))
            (Tree.witness (-96 / 17) false))
          (Tree.witness (-137 / 192) true)))))

private theorem cover5RRLRL : Exterior false true false (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false true false (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 cover5RRLRLTree (by decide +kernel)

private def cover5RRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-27 / 32) true)
                (Tree.witness (96 / 47) false))
              (Tree.witness (-163 / 192) true))
            (Tree.witness (-41 / 48) true))
          (Tree.witness (24 / 13) false))
        (Tree.witness (-57 / 64) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 29) true)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 97) false)
                (Tree.split
                  (Tree.witness (32 / 5) true)
                  (Tree.split
                    (Tree.witness (-155 / 192) true)
                    (Tree.witness (192 / 35) true))))
              (Tree.witness (192 / 31) true)))
          (Tree.witness (192 / 103) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-41 / 48) true)
                (Tree.split
                  (Tree.witness (6) true)
                  (Tree.witness (-27 / 32) true)))
              (Tree.witness (-27 / 32) true))
            (Tree.witness (-163 / 192) true))
          (Tree.witness (12 / 7) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-55 / 64) true)
          (Tree.witness (-185 / 192) true))
        (Tree.witness (-91 / 96) true))
      (Tree.split
        (Tree.witness (96 / 19) true)
        (Tree.split
          (Tree.witness (-41 / 48) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-63 / 64) true))))))

private theorem cover5RRLRRL : Exterior false true false (⟨(0), (1 / 2), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 2), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 cover5RRLRRLTree (by decide +kernel)

private def cover5RRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-169 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 17) false)
              (Tree.split
                (Tree.witness (-169 / 192) true)
                (Tree.split
                  (Tree.witness (32 / 5) true)
                  (Tree.witness (-83 / 96) true))))
            (Tree.split
              (Tree.witness (96 / 47) false)
              (Tree.split
                (Tree.witness (-85 / 96) true)
                (Tree.split
                  (Tree.witness (192 / 95) false)
                  (Tree.witness (-167 / 192) true)))))
          (Tree.witness (192 / 101) false))
        (Tree.split
          (Tree.witness (-167 / 192) true)
          (Tree.witness (16 / 9) false))))
    (Tree.split
      (Tree.witness (-187 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-175 / 192) true)
                (Tree.witness (-32 / 5) false))
              (Tree.witness (-192 / 29) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-179 / 192) true)
                (Tree.witness (-64 / 9) false))
              (Tree.witness (-96 / 13) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (24 / 13) false)
              (Tree.witness (-1) true))
            (Tree.witness (-1) true)))
        (Tree.witness (-15 / 16) true))))

private theorem cover5RRLRRR : Exterior false true false (⟨(1 / 2), (1), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(1 / 2), (1), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 cover5RRLRRRTree (by decide +kernel)


private theorem cover5RRLRR : Exterior false true false (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(0), (1 / 2), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(1 / 2), (1), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover5RRLRRL) (hr.symm ▸ cover5RRLRRR)


private theorem cover5RRLR : Exterior false true false (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover5RRLRL) (hr.symm ▸ cover5RRLRR)

public theorem cover5RRLR_checked : Exterior false true false (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (-1), (1)⟩ : Box) := cover5RRLR
private def cover7LLRLRRRRLRRRLLLRLRLLRLTree : Tree :=
  (Tree.split
    (Tree.witness (5 / 48) false)
    (Tree.split
      (Tree.split
        (Tree.witness (3 / 32) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-21 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (19 / 192) false)
                  (Tree.witness (-65 / 192) true))
                (Tree.witness (-29 / 96) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-61 / 192) true)
                      (Tree.witness (-137 / 192) true))
                    (Tree.witness (-137 / 192) true))
                  (Tree.witness (-21 / 64) true))
                (Tree.split
                  (Tree.witness (3 / 32) false)
                  (Tree.witness (-21 / 64) true)))))
          (Tree.witness (3 / 32) false)))
      (Tree.witness (3 / 32) false)))

private theorem cover7LLRLRRRRLRRRLLLRLRLLRL : Exterior false false false (⟨(-1 / 16), (0), (-1 / 4), (-3 / 16), (5 / 8), (3 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 16), (0), (-1 / 4), (-3 / 16), (5 / 8), (3 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 2 cover7LLRLRRRRLRRRLLLRLRLLRLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRLLLRLRLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (3 / 32) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (5 / 48) false)
            (Tree.split
              (Tree.split
                (Tree.witness (19 / 192) false)
                (Tree.split
                  (Tree.witness (-61 / 192) true)
                  (Tree.witness (3 / 32) false)))
              (Tree.witness (19 / 192) false)))
          (Tree.witness (192 / 49) true))
        (Tree.witness (17 / 192) false)))
    (Tree.witness (3 / 32) false))

private theorem cover7LLRLRRRRLRRRLLLRLRLLRRL : Exterior false false false (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (5 / 8), (11 / 16), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (5 / 8), (11 / 16), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 3 cover7LLRLRRRRLRRRLLLRLRLLRRLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRLLLRLRLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-71 / 96) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (5 / 48) false)
                    (Tree.witness (-35 / 48) true))
                  (Tree.witness (-35 / 48) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-21 / 64) true)
                    (Tree.witness (96 / 25) true))
                  (Tree.split
                    (Tree.witness (-31 / 96) true)
                    (Tree.witness (-17 / 24) true))))
              (Tree.split
                (Tree.witness (3 / 32) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-21 / 64) true)
                    (Tree.split
                      (Tree.witness (-5 / 16) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-139 / 192) true)
                          (Tree.witness (-31 / 96) true))
                        (Tree.witness (-29 / 96) true))))
                  (Tree.witness (3 / 32) false))))
            (Tree.split
              (Tree.split
                (Tree.witness (-35 / 48) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-31 / 96) true)
                      (Tree.witness (-17 / 24) true))
                    (Tree.witness (-23 / 32) true))
                  (Tree.witness (-23 / 32) true)))
              (Tree.split
                (Tree.witness (-35 / 48) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-61 / 192) true)
                    (Tree.witness (-137 / 192) true))
                  (Tree.witness (-23 / 32) true)))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-71 / 96) true)
                (Tree.witness (192 / 49) true))
              (Tree.split
                (Tree.witness (-71 / 96) true)
                (Tree.witness (64 / 17) true)))
            (Tree.witness (-47 / 64) true)))
        (Tree.split
          (Tree.witness (19 / 192) false)
          (Tree.witness (-143 / 192) true))))
    (Tree.split
      (Tree.witness (-71 / 96) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (3 / 32) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-35 / 48) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-61 / 192) true)
                    (Tree.split
                      (Tree.witness (19 / 192) false)
                      (Tree.witness (-35 / 48) true)))
                  (Tree.witness (17 / 192) false)))
              (Tree.witness (17 / 192) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-143 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (19 / 192) false)
                    (Tree.witness (-35 / 48) true))
                  (Tree.witness (-47 / 64) true)))
              (Tree.witness (17 / 192) false))
            (Tree.witness (-47 / 64) true)))
        (Tree.witness (1 / 12) false))))

private theorem cover7LLRLRRRRLRRRLLLRLRLLRRR : Exterior false false false (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 3 cover7LLRLRRRRLRRRLLLRLRLLRRRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRLLLRLRLLRR : Exterior false false false (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 2 = (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (5 / 8), (11 / 16), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 2 = (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 2 (hl.symm ▸ cover7LLRLRRRRLRRRLLLRLRLLRRL) (hr.symm ▸ cover7LLRLRRRRLRRRLLLRLRLLRRR)


private theorem cover7LLRLRRRRLRRRLLLRLRLLR : Exterior false false false (⟨(-1 / 16), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 16), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 1 = (⟨(-1 / 16), (0), (-1 / 4), (-3 / 16), (5 / 8), (3 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 16), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 1 = (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 16), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 1 (hl.symm ▸ cover7LLRLRRRRLRRRLLLRLRLLRL) (hr.symm ▸ cover7LLRLRRRRLRRRLLLRLRLLRR)

public theorem cover7LLRLRRRRLRRRLLLRLRLLR_checked : Exterior false false false (⟨(-1 / 16), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) := cover7LLRLRRRRLRRRLLLRLRLLR
private def cover7LRRLRRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 133) false)
            (Tree.split
              (Tree.split
                (Tree.witness (17 / 96) false)
                (Tree.split
                  (Tree.witness (48 / 35) false)
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (64 / 47) false)))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 133) false)
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 35) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-71 / 96) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.witness (-47 / 64) true)
                    (Tree.witness (25000000 / 5300587) true))))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.witness (64 / 51) false)
          (Tree.witness (48 / 35) false))))
    (Tree.witness (192 / 143) false))

private theorem cover7LRRLRRLLLLL : Exterior false false false (⟨(-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 1 cover7LRRLRRLLLLLTree (by decide +kernel)

private def cover7LRRLRRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-49 / 64) true)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-157 / 192) true))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (-13 / 16) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (-49 / 64) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-37 / 48) true)))
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-13 / 16) true))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (23 / 192) false))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (7 / 64) false)
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (32 / 7) true))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.witness (192 / 133) false)
                      (Tree.witness (3 / 32) false)))))
              (Tree.witness (24 / 19) false))
            (Tree.split
              (Tree.witness (5 / 48) false)
              (Tree.witness (-163 / 192) true))))))
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.witness (-161 / 192) true))
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.witness (-79 / 96) true))))

private theorem cover7LRRLRRLLLLR : Exterior false false false (⟨(-1 / 4), (0), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 4), (0), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 1 cover7LRRLRRLLLLRTree (by decide +kernel)


private theorem cover7LRRLRRLLLL : Exterior false false false (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 4), (0), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover7LRRLRRLLLLL) (hr.symm ▸ cover7LRRLRRLLLLR)

private def cover7LRRLRRLLLRTree : Tree :=
  (Tree.split
    (Tree.witness (96 / 23) true)
    (Tree.split
      (Tree.split
        (Tree.witness (96 / 23) true)
        (Tree.split
          (Tree.witness (192 / 43) true)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 47) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 49) true)
                  (Tree.split
                    (Tree.witness (64 / 15) true)
                    (Tree.split
                      (Tree.witness (17 / 192) false)
                      (Tree.witness (96 / 25) true))))
                (Tree.witness (48 / 11) true)))
            (Tree.witness (192 / 49) true))))
      (Tree.witness (192 / 43) true)))

private theorem cover7LRRLRRLLLR : Exterior false false false (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 0 cover7LRRLRRLLLRTree (by decide +kernel)


private theorem cover7LRRLRRLLL : Exterior false false false (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 = (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 = (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover7LRRLRRLLLL) (hr.symm ▸ cover7LRRLRRLLLR)

private def cover7LRRLRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-31 / 192) true)
            (Tree.witness (-7 / 32) true))
          (Tree.witness (-43 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 151) false)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (64 / 51) false)))
            (Tree.split
              (Tree.witness (96 / 73) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-23 / 96) true)
                  (Tree.split
                    (Tree.witness (24 / 19) false)
                    (Tree.witness (-1 / 4) true)))
                (Tree.witness (32 / 25) false))))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-1 / 4) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 143) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-11 / 64) true)
                  (Tree.witness (192 / 149) false))
                (Tree.witness (64 / 51) false)))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.witness (-13 / 64) true))
        (Tree.witness (8 / 7) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (-19 / 96) true)
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false))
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
                      (Tree.witness (48 / 11) true))
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.split
                    (Tree.witness (64 / 53) false)
                    (Tree.witness (1 / 12) false))))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (-161 / 192) true)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-41 / 192) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-157 / 192) true)
            (Tree.split
              (Tree.witness (192 / 157) false)
              (Tree.witness (-43 / 48) true)))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (17 / 192) false)
                (Tree.witness (32 / 29) false))
              (Tree.witness (-83 / 96) true)))))))

private theorem cover7LRRLRRLLRL : Exterior false false false (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 0 cover7LRRLRRLLRLTree (by decide +kernel)

private def cover7LRRLRRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-23 / 96) true)
        (Tree.split
          (Tree.witness (192 / 137) false)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.witness (-1 / 4) true))
        (Tree.witness (24 / 19) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-15 / 64) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-173 / 192) true)))
            (Tree.witness (32 / 21) false))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (64 / 49) false))
              (Tree.split
                (Tree.witness (1 / 12) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 47) true)
                    (Tree.witness (-1 / 4) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-83 / 96) true)
                      (Tree.witness (4) true))
                    (Tree.witness (13 / 192) false)))))
            (Tree.split
              (Tree.witness (96 / 65) false)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (24 / 17) false))))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (96 / 23) true)
          (Tree.witness (-23 / 96) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 47) true)
              (Tree.witness (-173 / 192) true))
            (Tree.witness (4) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-23 / 96) true)
              (Tree.split
                (Tree.witness (-23 / 96) true)
                (Tree.witness (-185 / 192) true)))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-47 / 48) true))))))))

private theorem cover7LRRLRRLLRR : Exterior false false false (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 0 cover7LRRLRRLLRRTree (by decide +kernel)


private theorem cover7LRRLRRLLR : Exterior false false false (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) 4 = (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) 4 = (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover7LRRLRRLLRL) (hr.symm ▸ cover7LRRLRRLLRR)


private theorem cover7LRRLRRLL : Exterior false false false (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover7LRRLRRLLL) (hr.symm ▸ cover7LRRLRRLLR)

public theorem cover7LRRLRRLL_checked : Exterior false false false (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) := cover7LRRLRRLL

end CFM.Six.PhaseCover
