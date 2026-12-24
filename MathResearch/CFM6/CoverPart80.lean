module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover3LLRLLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-31 / 48) true)
          (Tree.witness (-3 / 64) true))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (13 / 48) false)))
      (Tree.witness (-67 / 96) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-47 / 64) true)
          (Tree.split
            (Tree.witness (-143 / 192) true)
            (Tree.witness (-19 / 192) true)))
        (Tree.witness (-73 / 96) true))
      (Tree.witness (-149 / 192) true)))

private theorem cover3LLRLLRLLL : Exterior true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 cover3LLRLLRLLLTree (by decide +kernel)

private def cover3LLRLLRLLRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (17 / 64) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (17 / 64) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-96 / 17) true))
                    (Tree.witness (1 / 4) false))
                  (Tree.witness (-6) true))
                (Tree.witness (23 / 96) false))))
          (Tree.witness (47 / 192) false)))
      (Tree.witness (15 / 64) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-43 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-5 / 64) true)
                (Tree.witness (23 / 96) false))
              (Tree.witness (-19 / 192) true)))
          (Tree.witness (-19 / 192) true))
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
                          (Tree.witness (29 / 32) false)
                          (Tree.witness (-127 / 192) true))
                        (Tree.witness (-125 / 192) true)))
                    (Tree.witness (-17 / 192) true))
                  (Tree.witness (-127 / 192) true))
                (Tree.witness (-65 / 96) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-3 / 32) true)
                  (Tree.witness (-133 / 192) true))
                (Tree.witness (-67 / 96) true))))
          (Tree.witness (-1 / 12) true)))
      (Tree.witness (11 / 48) false)))

private theorem cover3LLRLLRLLRLLLLL : Exterior true false false (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4), (-1), (-1 / 2)⟩ : Box) 4 cover3LLRLLRLLRLLLLLTree (by decide +kernel)

private def cover3LLRLLRLLRLLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 11) true)
            (Tree.split
              (Tree.witness (-64 / 11) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (1 / 4) false)
                    (Tree.witness (25000000 / 5300587) false))
                  (Tree.witness (1 / 4) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (1 / 4) false)
                    (Tree.witness (7 / 8) false))
                  (Tree.witness (1 / 4) false)))))
          (Tree.witness (25000000 / 5300587) false))
        (Tree.witness (-48 / 7) true))
      (Tree.witness (-32 / 5) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (47 / 192) false)
          (Tree.witness (25000000 / 5300587) false))
        (Tree.witness (49 / 192) false))
      (Tree.split
        (Tree.split
          (Tree.witness (47 / 192) false)
          (Tree.witness (192 / 41) false))
        (Tree.split
          (Tree.witness (15 / 64) false)
          (Tree.witness (-96 / 13) true)))))

private theorem cover3LLRLLRLLRLLLLRL : Exterior true false false (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4)⟩ : Box) 0 cover3LLRLLRLLRLLLLRLTree (by decide +kernel)

private def cover3LLRLLRLLRLLLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (55 / 64) false)
              (Tree.witness (-5 / 48) true))
            (Tree.split
              (Tree.witness (83 / 96) false)
              (Tree.witness (-17 / 192) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (7 / 8) false)
              (Tree.witness (-3 / 32) true))
            (Tree.split
              (Tree.witness (85 / 96) false)
              (Tree.split
                (Tree.witness (-17 / 192) true)
                (Tree.split
                  (Tree.witness (49 / 192) false)
                  (Tree.witness (-3 / 32) true))))))
        (Tree.split
          (Tree.witness (-19 / 192) true)
          (Tree.split
            (Tree.witness (-7 / 64) true)
            (Tree.split
              (Tree.witness (41 / 48) false)
              (Tree.witness (-11 / 96) true)))))
      (Tree.witness (163 / 192) false))
    (Tree.split
      (Tree.witness (-5 / 48) true)
      (Tree.split
        (Tree.witness (-192 / 25) true)
        (Tree.witness (-23 / 192) true))))

private theorem cover3LLRLLRLLRLLLLRRLL : Exterior true false false (⟨(-1 / 2), (-3 / 8), (-1), (-7 / 8), (0), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (-3 / 8), (-1), (-7 / 8), (0), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) 2 cover3LLRLLRLLRLLLLRRLLTree (by decide +kernel)

private def cover3LLRLLRLLRLLLLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (167 / 192) false)
              (Tree.witness (-32 / 5) true))
            (Tree.witness (-192 / 31) true))
          (Tree.split
            (Tree.split
              (Tree.witness (43 / 48) false)
              (Tree.split
                (Tree.witness (23 / 96) false)
                (Tree.split
                  (Tree.witness (-192 / 31) true)
                  (Tree.witness (85 / 96) false))))
            (Tree.split
              (Tree.witness (173 / 192) false)
              (Tree.split
                (Tree.witness (23 / 96) false)
                (Tree.witness (-192 / 29) true)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (27 / 32) false)
              (Tree.witness (-7 / 64) true))
            (Tree.split
              (Tree.witness (163 / 192) false)
              (Tree.split
                (Tree.witness (-3 / 32) true)
                (Tree.witness (163 / 192) false))))
          (Tree.split
            (Tree.split
              (Tree.witness (55 / 64) false)
              (Tree.split
                (Tree.witness (-5 / 48) true)
                (Tree.witness (83 / 96) false)))
            (Tree.split
              (Tree.witness (167 / 192) false)
              (Tree.split
                (Tree.witness (-11 / 16) true)
                (Tree.witness (167 / 192) false))))))
      (Tree.witness (55 / 64) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-32 / 5) true)
          (Tree.witness (23 / 96) false))
        (Tree.witness (-5 / 48) true))
      (Tree.split
        (Tree.witness (-32 / 5) true)
        (Tree.split
          (Tree.witness (-192 / 29) true)
          (Tree.split
            (Tree.split
              (Tree.witness (167 / 192) false)
              (Tree.witness (-1 / 8) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-48 / 7) true)
                  (Tree.witness (-11 / 96) true))
                (Tree.witness (5 / 6) false))
              (Tree.witness (-7 / 64) true)))))))

private theorem cover3LLRLLRLLRLLLLRRLR : Exterior true false false (⟨(-1 / 2), (-3 / 8), (-7 / 8), (-3 / 4), (0), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (-3 / 8), (-7 / 8), (-3 / 4), (0), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) 2 cover3LLRLLRLLRLLLLRRLRTree (by decide +kernel)


private theorem cover3LLRLLRLLRLLLLRRL : Exterior true false false (⟨(-1 / 2), (-3 / 8), (-1), (-3 / 4), (0), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-3 / 8), (-1), (-3 / 4), (0), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) 1 = (⟨(-1 / 2), (-3 / 8), (-1), (-7 / 8), (0), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-3 / 8), (-1), (-3 / 4), (0), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) 1 = (⟨(-1 / 2), (-3 / 8), (-7 / 8), (-3 / 4), (0), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (-3 / 8), (-1), (-3 / 4), (0), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) 1 (hl.symm ▸ cover3LLRLLRLLRLLLLRRLL) (hr.symm ▸ cover3LLRLLRLLRLLLLRRLR)

private def cover3LLRLLRLLRLLLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (23 / 96) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (7 / 8) false)
                (Tree.witness (-11 / 96) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-131 / 192) true)
                  (Tree.witness (5 / 6) false))
                (Tree.witness (-19 / 192) true)))
            (Tree.witness (7 / 32) false)))
        (Tree.split
          (Tree.witness (192 / 43) false)
          (Tree.split
            (Tree.witness (5 / 6) false)
            (Tree.split
              (Tree.witness (41 / 48) false)
              (Tree.split
                (Tree.witness (79 / 96) false)
                (Tree.split
                  (Tree.witness (7 / 32) false)
                  (Tree.witness (157 / 192) false)))))))
      (Tree.split
        (Tree.witness (43 / 192) false)
        (Tree.split
          (Tree.witness (48 / 11) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-23 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-11 / 96) true)
                  (Tree.witness (5 / 6) false))
                (Tree.witness (-25 / 192) true)))
            (Tree.witness (43 / 192) false)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15 / 64) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-67 / 96) true)
                  (Tree.witness (27 / 32) false))
                (Tree.witness (11 / 48) false))
              (Tree.witness (-131 / 192) true))
            (Tree.witness (-67 / 96) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (173 / 192) false)
            (Tree.split
              (Tree.witness (64 / 15) false)
              (Tree.split
                (Tree.witness (167 / 192) false)
                (Tree.witness (11 / 48) false))))
          (Tree.split
            (Tree.witness (163 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (53 / 64) false)
                (Tree.split
                  (Tree.witness (41 / 192) false)
                  (Tree.witness (53 / 64) false)))
              (Tree.split
                (Tree.witness (161 / 192) false)
                (Tree.split
                  (Tree.witness (-65 / 96) true)
                  (Tree.witness (161 / 192) false)))))))
      (Tree.split
        (Tree.witness (43 / 192) false)
        (Tree.split
          (Tree.witness (96 / 23) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (11 / 48) false)
                  (Tree.witness (27 / 32) false))
                (Tree.witness (-11 / 96) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (11 / 48) false)
                  (Tree.witness (41 / 48) false))
                (Tree.witness (15 / 64) false)))
            (Tree.witness (7 / 32) false))))))

private theorem cover3LLRLLRLLRLLLLRRR : Exterior true false false (⟨(-3 / 8), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(-3 / 8), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) 1 cover3LLRLLRLLRLLLLRRRTree (by decide +kernel)


private theorem cover3LLRLLRLLRLLLLRR : Exterior true false false (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) 0 = (⟨(-1 / 2), (-3 / 8), (-1), (-3 / 4), (0), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) 0 = (⟨(-3 / 8), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) 0 (hl.symm ▸ cover3LLRLLRLLRLLLLRRL) (hr.symm ▸ cover3LLRLLRLLRLLLLRRR)


private theorem cover3LLRLLRLLRLLLLR : Exterior true false false (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (-1 / 4), (0), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (-1 / 4), (0), (-1), (-1 / 2)⟩ : Box) 4 = (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (-1 / 4), (0), (-1), (-1 / 2)⟩ : Box) 4 = (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (-1 / 4), (0), (-1), (-1 / 2)⟩ : Box) 4 (hl.symm ▸ cover3LLRLLRLLRLLLLRL) (hr.symm ▸ cover3LLRLLRLLRLLLLRR)


private theorem cover3LLRLLRLLRLLLL : Exterior true false false (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 3 = (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 3 = (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (-1 / 4), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 3 (hl.symm ▸ cover3LLRLLRLLRLLLLL) (hr.symm ▸ cover3LLRLLRLLRLLLLR)

private def cover3LLRLLRLLRLLLRTree : Tree :=
  (Tree.split
    (Tree.witness (15 / 64) false)
    (Tree.split
      (Tree.split
        (Tree.witness (-8) true)
        (Tree.witness (15 / 64) false))
      (Tree.split
        (Tree.witness (-19 / 192) true)
        (Tree.witness (43 / 192) false))))

private theorem cover3LLRLLRLLRLLLR : Exterior true false false (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 3 cover3LLRLLRLLRLLLRTree (by decide +kernel)


private theorem cover3LLRLLRLLRLLL : Exterior true false false (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 2 = (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 2 = (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 2 (hl.symm ▸ cover3LLRLLRLLRLLLL) (hr.symm ▸ cover3LLRLLRLLRLLLR)

private def cover3LLRLLRLLRLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-96 / 17) true)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (1 / 4) false))
        (Tree.witness (-21 / 32) true))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-11 / 16) true)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (1 / 4) false)
              (Tree.witness (-45 / 64) true))))
        (Tree.witness (-137 / 192) true))
      (Tree.witness (-23 / 32) true)))

private theorem cover3LLRLLRLLRLLRLL : Exterior true false false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4), (-1), (-1 / 2)⟩ : Box) 4 cover3LLRLLRLLRLLRLLTree (by decide +kernel)

private def cover3LLRLLRLLRLLRLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-6) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25 / 96) false)
            (Tree.witness (-31 / 48) true))
          (Tree.witness (-96 / 13) true))
        (Tree.split
          (Tree.witness (15 / 64) false)
          (Tree.witness (-192 / 29) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (-192 / 29) true))
        (Tree.witness (-64 / 9) true))))

private theorem cover3LLRLLRLLRLLRLRL : Exterior true false false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4)⟩ : Box) 0 cover3LLRLLRLLRLLRLRLTree (by decide +kernel)

private def cover3LLRLLRLLRLLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 11) true)
            (Tree.split
              (Tree.split
                (Tree.witness (173 / 192) false)
                (Tree.split
                  (Tree.witness (-131 / 192) true)
                  (Tree.witness (-32 / 5) true)))
              (Tree.witness (-43 / 64) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (41 / 48) false)
                (Tree.split
                  (Tree.witness (-65 / 96) true)
                  (Tree.witness (41 / 48) false)))
              (Tree.split
                (Tree.witness (-2 / 3) true)
                (Tree.split
                  (Tree.witness (-45 / 64) true)
                  (Tree.witness (41 / 48) false))))
            (Tree.witness (-127 / 192) true)))
        (Tree.witness (83 / 96) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 7) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-19 / 192) true)
                  (Tree.witness (-32 / 5) true))
                (Tree.witness (-11 / 96) true))
              (Tree.witness (-48 / 7) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-17 / 24) true)
                  (Tree.split
                    (Tree.witness (-48 / 7) true)
                    (Tree.witness (-19 / 192) true)))
                (Tree.witness (-7 / 64) true))
              (Tree.split
                (Tree.witness (-133 / 192) true)
                (Tree.witness (15 / 64) false)))))
        (Tree.witness (-96 / 13) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-127 / 192) true)
        (Tree.witness (83 / 96) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-32 / 5) true)
          (Tree.split
            (Tree.witness (-192 / 29) true)
            (Tree.witness (-137 / 192) true)))
        (Tree.witness (-192 / 29) true))))

private theorem cover3LLRLLRLLRLLRLRRL : Exterior true false false (⟨(-1 / 2), (-3 / 8), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (-3 / 8), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) 1 cover3LLRLLRLLRLLRLRRLTree (by decide +kernel)

private def cover3LLRLLRLLRLLRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-65 / 96) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (29 / 32) false)
              (Tree.witness (173 / 192) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-121 / 192) true)
                (Tree.witness (15 / 64) false))
              (Tree.witness (-127 / 192) true)))
          (Tree.split
            (Tree.witness (55 / 64) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-2 / 3) true)
                (Tree.split
                  (Tree.witness (-45 / 64) true)
                  (Tree.witness (27 / 32) false)))
              (Tree.witness (-133 / 192) true)))))
      (Tree.split
        (Tree.witness (43 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 7) true)
            (Tree.witness (43 / 192) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15 / 64) false)
                  (Tree.witness (83 / 96) false))
                (Tree.split
                  (Tree.witness (7 / 32) false)
                  (Tree.witness (-8) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-11 / 16) true)
                  (Tree.witness (83 / 96) false))
                (Tree.witness (-96 / 11) true)))
            (Tree.witness (7 / 32) false)))))
    (Tree.split
      (Tree.witness (-125 / 192) true)
      (Tree.split
        (Tree.witness (-17 / 24) true)
        (Tree.split
          (Tree.witness (-96 / 13) true)
          (Tree.split
            (Tree.witness (-96 / 11) true)
            (Tree.witness (-45 / 64) true))))))

private theorem cover3LLRLLRLLRLLRLRRR : Exterior true false false (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) 1 cover3LLRLLRLLRLLRLRRRTree (by decide +kernel)


private theorem cover3LLRLLRLLRLLRLRR : Exterior true false false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) 0 = (⟨(-1 / 2), (-3 / 8), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) 0 = (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) 0 (hl.symm ▸ cover3LLRLLRLLRLLRLRRL) (hr.symm ▸ cover3LLRLLRLLRLLRLRRR)


private theorem cover3LLRLLRLLRLLRLR : Exterior true false false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 4), (0), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 4), (0), (-1), (-1 / 2)⟩ : Box) 4 = (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 4), (0), (-1), (-1 / 2)⟩ : Box) 4 = (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 4), (0), (-1), (-1 / 2)⟩ : Box) 4 (hl.symm ▸ cover3LLRLLRLLRLLRLRL) (hr.symm ▸ cover3LLRLLRLLRLLRLRR)


private theorem cover3LLRLLRLLRLLRL : Exterior true false false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 3 = (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 3 = (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 4), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 3 (hl.symm ▸ cover3LLRLLRLLRLLRLL) (hr.symm ▸ cover3LLRLLRLLRLLRLR)

private def cover3LLRLLRLLRLLRRTree : Tree :=
  (Tree.split
    (Tree.witness (23 / 96) false)
    (Tree.split
      (Tree.witness (-96 / 11) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15 / 64) false)
                (Tree.witness (-11 / 96) true))
              (Tree.witness (-96 / 13) true))
            (Tree.witness (-11 / 96) true))
          (Tree.witness (-64 / 7) true))
        (Tree.split
          (Tree.witness (43 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (41 / 192) false)
              (Tree.split
                (Tree.witness (15 / 64) false)
                (Tree.split
                  (Tree.witness (-8) true)
                  (Tree.witness (5 / 24) false))))
            (Tree.witness (5 / 24) false))))))

private theorem cover3LLRLLRLLRLLRR : Exterior true false false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 3 cover3LLRLLRLLRLLRRTree (by decide +kernel)


private theorem cover3LLRLLRLLRLLR : Exterior true false false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 2 = (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 2 = (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 2 (hl.symm ▸ cover3LLRLLRLLRLLRL) (hr.symm ▸ cover3LLRLLRLLRLLRR)


private theorem cover3LLRLLRLLRLL : Exterior true false false (⟨(-1 / 2), (-1 / 4), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (-1 / 4), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 1 (hl.symm ▸ cover3LLRLLRLLRLLL) (hr.symm ▸ cover3LLRLLRLLRLLR)

private def cover3LLRLLRLLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (15 / 64) false)
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (23 / 96) false)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.split
            (Tree.split
              (Tree.witness (41 / 192) false)
              (Tree.witness (-45 / 64) true))
            (Tree.witness (-23 / 32) true))))
      (Tree.witness (41 / 192) false)))

private theorem cover3LLRLLRLLRLR : Exterior true false false (⟨(-1 / 4), (0), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 4), (0), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 1 cover3LLRLLRLLRLRTree (by decide +kernel)


private theorem cover3LLRLLRLLRL : Exterior true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(-1 / 2), (-1 / 4), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(-1 / 4), (0), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 (hl.symm ▸ cover3LLRLLRLLRLL) (hr.symm ▸ cover3LLRLLRLLRLR)

private def cover3LLRLLRLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-7 / 64) true)
            (Tree.split
              (Tree.witness (-67 / 96) true)
              (Tree.witness (-7 / 64) true)))
          (Tree.witness (-23 / 32) true))
        (Tree.split
          (Tree.witness (-23 / 192) true)
          (Tree.witness (-145 / 192) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1 / 8) true)
                (Tree.witness (151 / 192) false))
              (Tree.witness (-9 / 64) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (167 / 192) false)
                    (Tree.split
                      (Tree.witness (-11 / 96) true)
                      (Tree.split
                        (Tree.witness (161 / 192) false)
                        (Tree.witness (-11 / 96) true))))
                  (Tree.witness (-25 / 192) true))
                (Tree.witness (77 / 96) false))
              (Tree.witness (-1 / 8) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-23 / 192) true)
                    (Tree.witness (43 / 192) false))
                  (Tree.witness (-13 / 96) true))
                (Tree.witness (157 / 192) false))
              (Tree.witness (-25 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-11 / 16) true)
                (Tree.witness (27 / 32) false))
              (Tree.split
                (Tree.witness (-7 / 64) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-25 / 192) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-23 / 192) true)
                          (Tree.witness (13 / 16) false))
                        (Tree.witness (-13 / 96) true)))
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-1 / 8) true)
                          (Tree.witness (53 / 64) false))
                        (Tree.witness (-9 / 64) true))
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-17 / 24) true)
                          (Tree.witness (41 / 48) false))
                        (Tree.witness (-1 / 8) true))))
                  (Tree.witness (-7 / 48) true))))))
        (Tree.witness (-13 / 96) true)))
    (Tree.witness (-23 / 192) true))

private theorem cover3LLRLLRLLRRLL : Exterior true false false (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 cover3LLRLLRLLRRLLTree (by decide +kernel)

private def cover3LLRLLRLLRRLRLLTree : Tree :=
  (Tree.witness (-139 / 192) true)

private theorem cover3LLRLLRLLRRLRLL : Exterior true false false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (0)⟩ : Box) 4 cover3LLRLLRLLRRLRLLTree (by decide +kernel)

private def cover3LLRLLRLLRRLRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (169 / 192) false)
            (Tree.witness (-67 / 96) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-23 / 192) true)
              (Tree.witness (-137 / 192) true))
            (Tree.witness (-23 / 32) true)))
        (Tree.witness (13 / 16) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-5 / 48) true)
            (Tree.split
              (Tree.witness (-23 / 192) true)
              (Tree.witness (-139 / 192) true)))
          (Tree.witness (-25 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (53 / 64) false)
                (Tree.witness (-13 / 96) true))
              (Tree.witness (-192 / 25) true))
            (Tree.split
              (Tree.split
                (Tree.witness (27 / 32) false)
                (Tree.witness (-25 / 192) true))
              (Tree.split
                (Tree.witness (163 / 192) false)
                (Tree.split
                  (Tree.witness (-11 / 96) true)
                  (Tree.witness (41 / 48) false)))))
          (Tree.split
            (Tree.witness (-13 / 96) true)
            (Tree.split
              (Tree.witness (-7 / 48) true)
              (Tree.split
                (Tree.witness (13 / 16) false)
                (Tree.witness (-7 / 48) true)))))))
    (Tree.split
      (Tree.split
        (Tree.witness (-137 / 192) true)
        (Tree.witness (157 / 192) false))
      (Tree.split
        (Tree.witness (-23 / 32) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 29) true)
            (Tree.split
              (Tree.split
                (Tree.witness (163 / 192) false)
                (Tree.split
                  (Tree.witness (-17 / 24) true)
                  (Tree.witness (41 / 48) false)))
              (Tree.split
                (Tree.witness (-45 / 64) true)
                (Tree.witness (-192 / 23) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (155 / 192) false)
                (Tree.witness (-13 / 96) true))
              (Tree.split
                (Tree.witness (155 / 192) false)
                (Tree.split
                  (Tree.witness (-143 / 192) true)
                  (Tree.witness (155 / 192) false))))
            (Tree.split
              (Tree.split
                (Tree.witness (157 / 192) false)
                (Tree.witness (-23 / 192) true))
              (Tree.witness (-47 / 64) true)))))))

private theorem cover3LLRLLRLLRRLRLRLL : Exterior true false false (⟨(-1 / 2), (-3 / 8), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (-3 / 8), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) 1 cover3LLRLLRLLRRLRLRLLTree (by decide +kernel)

private def cover3LLRLLRLLRRLRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-139 / 192) true)
        (Tree.witness (55 / 64) false))
      (Tree.split
        (Tree.witness (-35 / 48) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (83 / 96) false)
                      (Tree.witness (-137 / 192) true))
                    (Tree.witness (-137 / 192) true))
                  (Tree.witness (79 / 96) false))
                (Tree.witness (-11 / 96) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-139 / 192) true)
                  (Tree.witness (53 / 64) false))
                (Tree.split
                  (Tree.witness (-23 / 32) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 25) true)
                      (Tree.witness (7 / 32) false))
                    (Tree.split
                      (Tree.witness (-23 / 192) true)
                      (Tree.witness (-45 / 64) true))))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-35 / 48) true)
                  (Tree.split
                    (Tree.witness (41 / 192) false)
                    (Tree.witness (-45 / 64) true)))
                (Tree.witness (13 / 64) false))
              (Tree.witness (-137 / 192) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-9 / 64) true)
              (Tree.split
                (Tree.witness (-45 / 64) true)
                (Tree.witness (-9 / 64) true)))
            (Tree.witness (-23 / 32) true)))))
    (Tree.witness (-133 / 192) true))

private theorem cover3LLRLLRLLRRLRLRLR : Exterior true false false (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound true false false (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) 1 cover3LLRLLRLLRRLRLRLRTree (by decide +kernel)


private theorem cover3LLRLLRLLRRLRLRL : Exterior true false false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) 0 = (⟨(-1 / 2), (-3 / 8), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) 0 = (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) 0 (hl.symm ▸ cover3LLRLLRLLRRLRLRLL) (hr.symm ▸ cover3LLRLLRLLRRLRLRLR)

private def cover3LLRLLRLLRRLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 71) false)
          (Tree.witness (49 / 64) false))
        (Tree.witness (-7 / 48) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-145 / 192) true)
          (Tree.witness (37 / 48) false))
        (Tree.split
          (Tree.witness (-37 / 48) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-29 / 192) true)
                (Tree.split
                  (Tree.witness (-35 / 48) true)
                  (Tree.witness (-7 / 48) true)))
              (Tree.witness (-35 / 48) true))
            (Tree.witness (-5 / 32) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-73 / 96) true)
          (Tree.witness (19 / 24) false))
        (Tree.witness (-13 / 96) true))
      (Tree.witness (-143 / 192) true)))

private theorem cover3LLRLLRLLRRLRLRR : Exterior true false false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 4), (0), (-1 / 4), (0)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 4), (0), (-1 / 4), (0)⟩ : Box) 0 cover3LLRLLRLLRRLRLRRTree (by decide +kernel)


private theorem cover3LLRLLRLLRRLRLR : Exterior true false false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) 4 = (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) 4 = (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 4), (0), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) 4 (hl.symm ▸ cover3LLRLLRLLRRLRLRL) (hr.symm ▸ cover3LLRLLRLLRRLRLRR)


private theorem cover3LLRLLRLLRRLRL : Exterior true false false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 3 = (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 3 = (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 3 (hl.symm ▸ cover3LLRLLRLLRRLRLL) (hr.symm ▸ cover3LLRLLRLLRRLRLR)

private def cover3LLRLLRLLRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-3 / 32) true)
        (Tree.witness (-3 / 4) true))
      (Tree.witness (-149 / 192) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-25 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-7 / 64) true)
                  (Tree.witness (-35 / 48) true))
                (Tree.witness (-71 / 96) true))
              (Tree.split
                (Tree.witness (-96 / 11) true)
                (Tree.witness (-1 / 8) true)))
            (Tree.witness (-13 / 96) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-23 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1 / 8) true)
                  (Tree.witness (19 / 96) false))
                (Tree.witness (-7 / 48) true)))
            (Tree.witness (-9 / 64) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-73 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-47 / 64) true)
                        (Tree.split
                          (Tree.witness (-8) true)
                          (Tree.split
                            (Tree.witness (-1 / 8) true)
                            (Tree.witness (-47 / 64) true))))
                      (Tree.witness (-1 / 8) true))
                    (Tree.split
                      (Tree.witness (-139 / 192) true)
                      (Tree.witness (41 / 192) false)))
                  (Tree.witness (-23 / 32) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-9 / 64) true)
                    (Tree.witness (-73 / 96) true))
                  (Tree.witness (-49 / 64) true))))
            (Tree.witness (13 / 64) false))))
      (Tree.witness (-13 / 96) true)))

private theorem cover3LLRLLRLLRRLRR : Exterior true false false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 3 cover3LLRLLRLLRRLRRTree (by decide +kernel)


private theorem cover3LLRLLRLLRRLR : Exterior true false false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 = (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 = (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 (hl.symm ▸ cover3LLRLLRLLRRLRL) (hr.symm ▸ cover3LLRLLRLLRRLRR)


private theorem cover3LLRLLRLLRRL : Exterior true false false (⟨(-1 / 2), (-1 / 4), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 = (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 = (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (-1 / 4), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 (hl.symm ▸ cover3LLRLLRLLRRLL) (hr.symm ▸ cover3LLRLLRLLRRLR)

private def cover3LLRLLRLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-3 / 4) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-23 / 32) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (77 / 96) false)
                          (Tree.witness (5 / 24) false))
                        (Tree.witness (13 / 64) false))
                      (Tree.witness (37 / 192) false))
                    (Tree.split
                      (Tree.witness (155 / 192) false)
                      (Tree.witness (-67 / 96) true))))
                (Tree.split
                  (Tree.witness (-139 / 192) true)
                  (Tree.split
                    (Tree.witness (13 / 64) false)
                    (Tree.witness (-13 / 96) true))))
              (Tree.split
                (Tree.split
                  (Tree.witness (-71 / 96) true)
                  (Tree.split
                    (Tree.witness (13 / 64) false)
                    (Tree.witness (-45 / 64) true)))
                (Tree.witness (19 / 96) false)))
            (Tree.witness (-137 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-73 / 96) true)
                  (Tree.witness (-7 / 48) true))
                (Tree.witness (-5 / 32) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-149 / 192) true)
                  (Tree.split
                    (Tree.witness (-139 / 192) true)
                    (Tree.witness (-5 / 32) true)))
                (Tree.witness (-3 / 4) true)))
            (Tree.witness (-73 / 96) true))))
      (Tree.split
        (Tree.witness (-3 / 4) true)
        (Tree.split
          (Tree.witness (37 / 192) false)
          (Tree.witness (-13 / 96) true))))
    (Tree.split
      (Tree.witness (-23 / 32) true)
      (Tree.split
        (Tree.witness (-19 / 24) true)
        (Tree.split
          (Tree.witness (3 / 16) false)
          (Tree.witness (-25 / 32) true)))))

private theorem cover3LLRLLRLLRRR : Exterior true false false (⟨(-1 / 4), (0), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 4), (0), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 cover3LLRLLRLLRRRTree (by decide +kernel)


private theorem cover3LLRLLRLLRR : Exterior true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 = (⟨(-1 / 2), (-1 / 4), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 = (⟨(-1 / 4), (0), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 (hl.symm ▸ cover3LLRLLRLLRRL) (hr.symm ▸ cover3LLRLLRLLRRR)


private theorem cover3LLRLLRLLR : Exterior true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover3LLRLLRLLRL) (hr.symm ▸ cover3LLRLLRLLRR)


private theorem cover3LLRLLRLL : Exterior true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover3LLRLLRLLL) (hr.symm ▸ cover3LLRLLRLLR)

private def cover3LLRLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (15 / 64) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-11 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-143 / 192) true)
              (Tree.witness (-7 / 64) true))
            (Tree.witness (-11 / 96) true)))
        (Tree.witness (25 / 96) false)))
    (Tree.split
      (Tree.witness (43 / 192) false)
      (Tree.split
        (Tree.witness (-1 / 8) true)
        (Tree.witness (19 / 96) false))))

private theorem cover3LLRLLRLR : Exterior true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) 3 cover3LLRLLRLRTree (by decide +kernel)


private theorem cover3LLRLLRL : Exterior true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover3LLRLLRLL) (hr.symm ▸ cover3LLRLLRLR)

private def cover3LLRLLRRLLTree : Tree :=
  (Tree.witness (-35 / 48) true)

private theorem cover3LLRLLRRLL : Exterior true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 cover3LLRLLRRLLTree (by decide +kernel)

private def cover3LLRLLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-32 / 5) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-48 / 7) true))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (55 / 64) false))
                  (Tree.witness (-96 / 11) true))
                (Tree.witness (-133 / 192) true))
              (Tree.witness (-133 / 192) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 7) true)
              (Tree.witness (-17 / 24) true))
            (Tree.witness (-23 / 32) true))
          (Tree.split
            (Tree.witness (-192 / 25) true)
            (Tree.split
              (Tree.witness (-192 / 23) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-47 / 64) true)
                    (Tree.witness (-96 / 11) true))
                  (Tree.witness (7 / 32) false))
                (Tree.split
                  (Tree.witness (-35 / 48) true)
                  (Tree.witness (-64 / 5) true)))))))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-64 / 7) true)
            (Tree.split
              (Tree.witness (-32 / 3) true)
              (Tree.witness (-73 / 96) true))))))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (11 / 48) false)
                (Tree.witness (-11 / 16) true))
              (Tree.witness (-67 / 96) true))
            (Tree.witness (-133 / 192) true))))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover3LLRLLRRLRL : Exterior true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 cover3LLRLLRRLRLTree (by decide +kernel)

private def cover3LLRLLRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-49 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-45 / 64) true)
                  (Tree.split
                    (Tree.witness (-145 / 192) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (169 / 192) false)
                        (Tree.witness (-35 / 48) true))
                      (Tree.witness (-47 / 64) true))))
                (Tree.witness (-71 / 96) true))
              (Tree.witness (-71 / 96) true))
            (Tree.witness (-71 / 96) true)))
        (Tree.split
          (Tree.witness (-25 / 32) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-145 / 192) true)
                    (Tree.split
                      (Tree.witness (-192 / 25) true)
                      (Tree.split
                        (Tree.witness (-96 / 11) true)
                        (Tree.witness (-145 / 192) true))))
                  (Tree.split
                    (Tree.witness (-35 / 48) true)
                    (Tree.split
                      (Tree.witness (-192 / 23) true)
                      (Tree.witness (-1 / 8) true))))
                (Tree.split
                  (Tree.witness (-3 / 4) true)
                  (Tree.split
                    (Tree.witness (-151 / 192) true)
                    (Tree.witness (-192 / 17) true))))
              (Tree.split
                (Tree.split
                  (Tree.witness (-143 / 192) true)
                  (Tree.split
                    (Tree.witness (-25 / 32) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-192 / 19) true)
                        (Tree.witness (-145 / 192) true))
                      (Tree.witness (-37 / 48) true))))
                (Tree.witness (-25 / 32) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-49 / 64) true)
                  (Tree.witness (-7 / 48) true))
                (Tree.witness (-155 / 192) true))
              (Tree.witness (-155 / 192) true)))))
      (Tree.witness (-37 / 48) true))
    (Tree.witness (-37 / 48) true))

private theorem cover3LLRLLRRLRR : Exterior true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 cover3LLRLLRRLRRTree (by decide +kernel)


private theorem cover3LLRLLRRLR : Exterior true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover3LLRLLRRLRL) (hr.symm ▸ cover3LLRLLRRLRR)


private theorem cover3LLRLLRRL : Exterior true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover3LLRLLRRLL) (hr.symm ▸ cover3LLRLLRRLR)

private def cover3LLRLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (25 / 96) false)
        (Tree.witness (-137 / 192) true))
      (Tree.witness (-23 / 32) true))
    (Tree.witness (-143 / 192) true))

private theorem cover3LLRLLRRRL : Exterior true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (0)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 cover3LLRLLRRRLTree (by decide +kernel)

private def cover3LLRLLRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15 / 64) false)
          (Tree.split
            (Tree.witness (-96 / 11) true)
            (Tree.split
              (Tree.witness (-192 / 19) true)
              (Tree.witness (7 / 32) false))))
        (Tree.witness (7 / 32) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 5) true)
              (Tree.witness (-3 / 4) true))
            (Tree.witness (-49 / 64) true))
          (Tree.witness (-16) true))
        (Tree.split
          (Tree.witness (23 / 96) false)
          (Tree.witness (-96 / 5) true))))
    (Tree.split
      (Tree.witness (5 / 24) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 5) true)
              (Tree.witness (-145 / 192) true))
            (Tree.witness (-49 / 64) true)))
        (Tree.witness (41 / 192) false))))

private theorem cover3LLRLLRRRRL : Exterior true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 cover3LLRLLRRRRLTree (by decide +kernel)

private def cover3LLRLLRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-19 / 192) true)
              (Tree.witness (-151 / 192) true))
            (Tree.witness (-13 / 16) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 96) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-49 / 64) true)
                    (Tree.witness (-12) true))
                  (Tree.witness (-25 / 192) true)))
              (Tree.split
                (Tree.witness (3 / 16) false)
                (Tree.split
                  (Tree.witness (-145 / 192) true)
                  (Tree.witness (3 / 16) false))))
            (Tree.split
              (Tree.witness (-9 / 64) true)
              (Tree.split
                (Tree.witness (-5 / 32) true)
                (Tree.witness (-53 / 64) true)))))
        (Tree.witness (-23 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-79 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-49 / 64) true)
                  (Tree.split
                    (Tree.witness (-51 / 64) true)
                    (Tree.witness (-96 / 7) true)))
                (Tree.witness (-77 / 96) true))
              (Tree.witness (-51 / 64) true))
            (Tree.witness (-161 / 192) true)))
        (Tree.split
          (Tree.witness (-19 / 24) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-23 / 192) true)
                (Tree.witness (-48) true))
              (Tree.split
                (Tree.witness (3 / 16) false)
                (Tree.witness (-155 / 192) true)))
            (Tree.split
              (Tree.witness (-13 / 96) true)
              (Tree.witness (-163 / 192) true))))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-157 / 192) true)
          (Tree.split
            (Tree.witness (17 / 96) false)
            (Tree.witness (-5 / 6) true)))
        (Tree.witness (17 / 96) false))
      (Tree.witness (-77 / 96) true)))

private theorem cover3LLRLLRRRRR : Exterior true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 cover3LLRLLRRRRRTree (by decide +kernel)


private theorem cover3LLRLLRRRR : Exterior true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover3LLRLLRRRRL) (hr.symm ▸ cover3LLRLLRRRRR)


private theorem cover3LLRLLRRR : Exterior true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover3LLRLLRRRL) (hr.symm ▸ cover3LLRLLRRRR)


private theorem cover3LLRLLRR : Exterior true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover3LLRLLRRL) (hr.symm ▸ cover3LLRLLRRR)


private theorem cover3LLRLLR : Exterior true false false (⟨(-1 / 2), (0), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (0), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover3LLRLLRL) (hr.symm ▸ cover3LLRLLRR)

public theorem cover3LLRLLR_checked : Exterior true false false (⟨(-1 / 2), (0), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := cover3LLRLLR
private def cover5LLRRRRRRRLRLLLRLLLLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLRTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLLLLR_checked : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLR
private def cover5LLRRRRRRRLRLLLRLRLLLRLLLLLLLTree : Tree :=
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
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.witness (25000000 / 5300587) true))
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
                  (Tree.witness (-60607241 / 100000000) true)))))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLLLLLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLLLLLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-60607241 / 100000000) true)
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-115 / 192) true))
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLLLLLRL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (1 / 2), (17 / 32), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (1 / 2), (17 / 32), (1 / 4), (5 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLLLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLLLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-192 / 149) false))
                    (Tree.witness (-50000000 / 18699419) true))
                  (Tree.witness (192 / 41) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-7 / 24) true)))
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-7 / 24) true))))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-7 / 24) true))))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (-115 / 192) true))
              (Tree.witness (-19 / 64) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-29 / 96) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-55 / 192) true)
                (Tree.split
                  (Tree.witness (-29 / 96) true)
                  (Tree.witness (-60607241 / 100000000) true))))))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLLLLLRR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (17 / 32), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (17 / 32), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLLLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLLLLLR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 3 = (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (1 / 2), (17 / 32), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 3 = (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (17 / 32), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLLLLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 2 = (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 2 = (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLLLLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLLLLRTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLLLLR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLLLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 1 = (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 1 = (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLLLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (25000000 / 5300587) true))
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
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-29 / 48) true))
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
                        (Tree.split
                          (Tree.witness (25000000 / 5300587) true)
                          (Tree.witness (-60607241 / 100000000) true))
                        (Tree.witness (25000000 / 5300587) true)))
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-19 / 64) true))))
              (Tree.witness (25000000 / 5300587) true)))))
      (Tree.split
        (Tree.witness (-115 / 192) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-59 / 192) true))
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-7 / 24) true)))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))))
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLLLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLLL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 0 = (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 0 = (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-59 / 192) true)
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-59 / 192) true)
        (Tree.split
          (Tree.witness (-1 / 3) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-29 / 96) true)
              (Tree.split
                (Tree.witness (-31 / 96) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLLR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (5 / 16), (3 / 8)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (3 / 8)⟩ : Box) 4 = (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (3 / 8)⟩ : Box) 4 = (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (3 / 8)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLLR)

public theorem cover5LLRRRRRRRLRLLLRLRLLLRLLL_checked : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (3 / 8)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLLLRLLL
private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-96 / 73) false)))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (7 / 48) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (9 / 64) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (9 / 64) false)))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.witness (7 / 48) false)
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-96 / 73) false)
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.witness (-64 / 49) false)
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRRLLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (9 / 16), (43 / 64), (11 / 16), (5 / 16), (21 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (9 / 16), (43 / 64), (11 / 16), (5 / 16), (21 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 43) true)
              (Tree.split
                (Tree.witness (7 / 48) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-96 / 73) false))
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.witness (-192 / 145) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (7 / 48) false)
            (Tree.split
              (Tree.split
                (Tree.witness (7 / 48) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-96 / 73) false))
                    (Tree.witness (192 / 43) true))
                  (Tree.witness (7 / 48) false)))
              (Tree.witness (7 / 48) false)))
          (Tree.split
            (Tree.witness (192 / 43) true)
            (Tree.split
              (Tree.split
                (Tree.witness (7 / 48) false)
                (Tree.witness (32 / 7) true))
              (Tree.witness (7 / 48) false)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (32 / 7) true))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (192 / 43) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (7 / 48) false)
            (Tree.witness (-96 / 73) false))
          (Tree.split
            (Tree.witness (7 / 48) false)
            (Tree.witness (-96 / 73) false)))
        (Tree.witness (9 / 64) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (192 / 43) true))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (192 / 43) true)
              (Tree.split
                (Tree.witness (9 / 64) false)
                (Tree.witness (-1638027 / 6250000) true))))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRRLLRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-43 / 128), (-21 / 64), (35 / 64), (71 / 128), (43 / 64), (11 / 16), (5 / 16), (21 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-43 / 128), (-21 / 64), (35 / 64), (71 / 128), (43 / 64), (11 / 16), (5 / 16), (21 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-96 / 73) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-13 / 48) true)
            (Tree.witness (-64 / 49) false))
          (Tree.split
            (Tree.witness (192 / 43) true)
            (Tree.witness (-64 / 49) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 73) false)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-13 / 48) true)
                      (Tree.witness (-96 / 73) false))))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-96 / 73) false))))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-192 / 145) false))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 43) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 73) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 43) true)
                      (Tree.witness (-96 / 73) false))
                    (Tree.witness (192 / 43) true)))
                (Tree.witness (192 / 43) true)))
            (Tree.witness (-192 / 145) false)))))
    (Tree.split
      (Tree.witness (-96 / 73) false)
      (Tree.split
        (Tree.witness (-192 / 145) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-96 / 73) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 145) false)
                (Tree.witness (-13 / 48) true))
              (Tree.split
                (Tree.witness (7 / 48) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-96 / 73) false))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRRLLRR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-43 / 128), (-21 / 64), (71 / 128), (9 / 16), (43 / 64), (11 / 16), (5 / 16), (21 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-43 / 128), (-21 / 64), (71 / 128), (9 / 16), (43 / 64), (11 / 16), (5 / 16), (21 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRRLLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-43 / 128), (-21 / 64), (35 / 64), (9 / 16), (43 / 64), (11 / 16), (5 / 16), (21 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-43 / 128), (-21 / 64), (35 / 64), (9 / 16), (43 / 64), (11 / 16), (5 / 16), (21 / 64)⟩ : Box) 2 = (⟨(-11 / 64), (-21 / 128), (-43 / 128), (-21 / 64), (35 / 64), (71 / 128), (43 / 64), (11 / 16), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-43 / 128), (-21 / 64), (35 / 64), (9 / 16), (43 / 64), (11 / 16), (5 / 16), (21 / 64)⟩ : Box) 2 = (⟨(-11 / 64), (-21 / 128), (-43 / 128), (-21 / 64), (71 / 128), (9 / 16), (43 / 64), (11 / 16), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-43 / 128), (-21 / 64), (35 / 64), (9 / 16), (43 / 64), (11 / 16), (5 / 16), (21 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRRLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (43 / 64), (11 / 16), (5 / 16), (21 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (43 / 64), (11 / 16), (5 / 16), (21 / 64)⟩ : Box) 1 = (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (9 / 16), (43 / 64), (11 / 16), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (43 / 64), (11 / 16), (5 / 16), (21 / 64)⟩ : Box) 1 = (⟨(-11 / 64), (-21 / 128), (-43 / 128), (-21 / 64), (35 / 64), (9 / 16), (43 / 64), (11 / 16), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (43 / 64), (11 / 16), (5 / 16), (21 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRRLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRRLRLTree : Tree :=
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
            (Tree.witness (7 / 48) false)
            (Tree.split
              (Tree.witness (7 / 48) false)
              (Tree.witness (-64 / 49) false)))
          (Tree.witness (9 / 64) false))
        (Tree.split
          (Tree.witness (-13 / 48) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (7 / 48) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (7 / 48) false))))))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-13 / 48) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRRLRL : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (35 / 64), (9 / 16), (43 / 64), (11 / 16), (5 / 16), (21 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (35 / 64), (9 / 16), (43 / 64), (11 / 16), (5 / 16), (21 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (9 / 64) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-13 / 48) true)
          (Tree.witness (192 / 43) true))
        (Tree.split
          (Tree.witness (7 / 48) false)
          (Tree.split
            (Tree.witness (9 / 64) false)
            (Tree.split
              (Tree.witness (192 / 43) true)
              (Tree.witness (9 / 64) false))))))
    (Tree.witness (7 / 48) false))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRRLRRL : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (35 / 64), (71 / 128), (43 / 64), (11 / 16), (5 / 16), (21 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (35 / 64), (71 / 128), (43 / 64), (11 / 16), (5 / 16), (21 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRRLRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (7 / 48) false)
        (Tree.witness (-121 / 192) true))
      (Tree.witness (-121 / 192) true))
    (Tree.witness (-61 / 96) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRRLRRRLL : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (71 / 128), (9 / 16), (43 / 64), (87 / 128), (5 / 16), (41 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (71 / 128), (9 / 16), (43 / 64), (87 / 128), (5 / 16), (41 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRRLRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRRLRRRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 43) true)
                (Tree.witness (-17 / 64) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 73) false)
                  (Tree.witness (-13 / 48) true))
                (Tree.split
                  (Tree.witness (7 / 48) false)
                  (Tree.witness (-1638027 / 6250000) true)))))
          (Tree.split
            (Tree.witness (-13 / 48) true)
            (Tree.split
              (Tree.witness (7 / 48) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-61 / 96) true)
                  (Tree.witness (-13 / 48) true))
                (Tree.witness (7 / 48) false)))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.witness (7 / 48) false)
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 73) false)
          (Tree.split
            (Tree.witness (-192 / 145) false)
            (Tree.witness (-121 / 192) true)))
        (Tree.witness (-13 / 48) true))
      (Tree.split
        (Tree.witness (-192 / 145) false)
        (Tree.witness (-13 / 48) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRRLRRRLRLL : Exterior false true false (⟨(-21 / 128), (-41 / 256), (-43 / 128), (-85 / 256), (71 / 128), (9 / 16), (43 / 64), (87 / 128), (41 / 128), (21 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-41 / 256), (-43 / 128), (-85 / 256), (71 / 128), (9 / 16), (43 / 64), (87 / 128), (41 / 128), (21 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRRLRRRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRRLRRRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 43) true)
          (Tree.split
            (Tree.split
              (Tree.witness (7 / 48) false)
              (Tree.witness (-121 / 192) true))
            (Tree.witness (-121 / 192) true)))
        (Tree.witness (192 / 43) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (7 / 48) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-121 / 192) true)
                  (Tree.witness (192 / 43) true))
                (Tree.witness (7 / 48) false)))
            (Tree.witness (192 / 43) true))
          (Tree.witness (9 / 64) false))
        (Tree.split
          (Tree.witness (192 / 43) true)
          (Tree.split
            (Tree.witness (-13 / 48) true)
            (Tree.witness (192 / 43) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-121 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 43) true)
              (Tree.witness (-192 / 145) false))
            (Tree.witness (192 / 43) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 43) true)
                (Tree.split
                  (Tree.witness (-121 / 192) true)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.split
                (Tree.witness (-121 / 192) true)
                (Tree.split
                  (Tree.witness (-61 / 96) true)
                  (Tree.witness (-13 / 48) true))))
            (Tree.witness (192 / 43) true))))
      (Tree.split
        (Tree.witness (-192 / 145) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-13 / 48) true)
              (Tree.witness (-96 / 73) false))
            (Tree.split
              (Tree.witness (192 / 43) true)
              (Tree.witness (-96 / 73) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-13 / 48) true)
                    (Tree.witness (-61 / 96) true))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-13 / 48) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-61 / 96) true)
                  (Tree.witness (-53 / 192) true))
                (Tree.witness (-192 / 145) false)))
            (Tree.split
              (Tree.witness (192 / 43) true)
              (Tree.witness (-121 / 192) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRRLRRRLRLR : Exterior false true false (⟨(-21 / 128), (-41 / 256), (-85 / 256), (-21 / 64), (71 / 128), (9 / 16), (43 / 64), (87 / 128), (41 / 128), (21 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-41 / 256), (-85 / 256), (-21 / 64), (71 / 128), (9 / 16), (43 / 64), (87 / 128), (41 / 128), (21 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRRLRRRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRRLRRRLRL : Exterior false true false (⟨(-21 / 128), (-41 / 256), (-43 / 128), (-21 / 64), (71 / 128), (9 / 16), (43 / 64), (87 / 128), (41 / 128), (21 / 64)⟩ : Box) := by
  have hl : left (⟨(-21 / 128), (-41 / 256), (-43 / 128), (-21 / 64), (71 / 128), (9 / 16), (43 / 64), (87 / 128), (41 / 128), (21 / 64)⟩ : Box) 1 = (⟨(-21 / 128), (-41 / 256), (-43 / 128), (-85 / 256), (71 / 128), (9 / 16), (43 / 64), (87 / 128), (41 / 128), (21 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-21 / 128), (-41 / 256), (-43 / 128), (-21 / 64), (71 / 128), (9 / 16), (43 / 64), (87 / 128), (41 / 128), (21 / 64)⟩ : Box) 1 = (⟨(-21 / 128), (-41 / 256), (-85 / 256), (-21 / 64), (71 / 128), (9 / 16), (43 / 64), (87 / 128), (41 / 128), (21 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-21 / 128), (-41 / 256), (-43 / 128), (-21 / 64), (71 / 128), (9 / 16), (43 / 64), (87 / 128), (41 / 128), (21 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRRLRRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRRLRRRLRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRRLRRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (9 / 64) false)
          (Tree.witness (-53 / 192) true))
        (Tree.witness (9 / 64) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-61 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.split
                  (Tree.witness (-121 / 192) true)
                  (Tree.witness (-13 / 48) true))))
            (Tree.split
              (Tree.witness (-53 / 192) true)
              (Tree.witness (-121 / 192) true))))
        (Tree.split
          (Tree.witness (9 / 64) false)
          (Tree.split
            (Tree.witness (-13 / 48) true)
            (Tree.witness (9 / 64) false)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-61 / 96) true)
          (Tree.split
            (Tree.witness (192 / 43) true)
            (Tree.witness (7 / 48) false)))
        (Tree.witness (7 / 48) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-31 / 48) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-121 / 192) true)
                  (Tree.split
                    (Tree.witness (-41 / 64) true)
                    (Tree.witness (-53 / 192) true)))
                (Tree.witness (-61 / 96) true))
              (Tree.witness (-61 / 96) true))
            (Tree.witness (-41 / 64) true)))
        (Tree.split
          (Tree.witness (-41 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (7 / 48) false)
                (Tree.witness (-61 / 96) true))
              (Tree.witness (-61 / 96) true))
            (Tree.witness (-61 / 96) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRRLRRRLRR : Exterior false true false (⟨(-41 / 256), (-5 / 32), (-43 / 128), (-21 / 64), (71 / 128), (9 / 16), (43 / 64), (87 / 128), (41 / 128), (21 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-41 / 256), (-5 / 32), (-43 / 128), (-21 / 64), (71 / 128), (9 / 16), (43 / 64), (87 / 128), (41 / 128), (21 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRRLRRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRRLRRRLR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (71 / 128), (9 / 16), (43 / 64), (87 / 128), (41 / 128), (21 / 64)⟩ : Box) := by
  have hl : left (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (71 / 128), (9 / 16), (43 / 64), (87 / 128), (41 / 128), (21 / 64)⟩ : Box) 0 = (⟨(-21 / 128), (-41 / 256), (-43 / 128), (-21 / 64), (71 / 128), (9 / 16), (43 / 64), (87 / 128), (41 / 128), (21 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (71 / 128), (9 / 16), (43 / 64), (87 / 128), (41 / 128), (21 / 64)⟩ : Box) 0 = (⟨(-41 / 256), (-5 / 32), (-43 / 128), (-21 / 64), (71 / 128), (9 / 16), (43 / 64), (87 / 128), (41 / 128), (21 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (71 / 128), (9 / 16), (43 / 64), (87 / 128), (41 / 128), (21 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRRLRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRRLRRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRRLRRRL : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (71 / 128), (9 / 16), (43 / 64), (87 / 128), (5 / 16), (21 / 64)⟩ : Box) := by
  have hl : left (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (71 / 128), (9 / 16), (43 / 64), (87 / 128), (5 / 16), (21 / 64)⟩ : Box) 4 = (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (71 / 128), (9 / 16), (43 / 64), (87 / 128), (5 / 16), (41 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (71 / 128), (9 / 16), (43 / 64), (87 / 128), (5 / 16), (21 / 64)⟩ : Box) 4 = (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (71 / 128), (9 / 16), (43 / 64), (87 / 128), (41 / 128), (21 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (71 / 128), (9 / 16), (43 / 64), (87 / 128), (5 / 16), (21 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRRLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRRLRRRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRRLRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (9 / 64) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (7 / 48) false)
          (Tree.split
            (Tree.split
              (Tree.witness (7 / 48) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (7 / 48) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (9 / 64) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (192 / 43) true))
                (Tree.witness (9 / 64) false)))
            (Tree.witness (9 / 64) false))
          (Tree.split
            (Tree.split
              (Tree.witness (7 / 48) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 145) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 43) true)
                      (Tree.witness (-192 / 145) false))
                    (Tree.witness (-96 / 73) false)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-13 / 48) true)
                    (Tree.witness (-192 / 145) false))
                  (Tree.split
                    (Tree.witness (7 / 48) false)
                    (Tree.witness (-192 / 145) false)))))
            (Tree.split
              (Tree.witness (9 / 64) false)
              (Tree.split
                (Tree.witness (-192 / 145) false)
                (Tree.witness (9 / 64) false))))))
      (Tree.witness (9 / 64) false)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRRLRRRR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (71 / 128), (9 / 16), (87 / 128), (11 / 16), (5 / 16), (21 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (71 / 128), (9 / 16), (87 / 128), (11 / 16), (5 / 16), (21 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRRLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRRLRRR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (71 / 128), (9 / 16), (43 / 64), (11 / 16), (5 / 16), (21 / 64)⟩ : Box) := by
  have hl : left (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (71 / 128), (9 / 16), (43 / 64), (11 / 16), (5 / 16), (21 / 64)⟩ : Box) 3 = (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (71 / 128), (9 / 16), (43 / 64), (87 / 128), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (71 / 128), (9 / 16), (43 / 64), (11 / 16), (5 / 16), (21 / 64)⟩ : Box) 3 = (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (71 / 128), (9 / 16), (87 / 128), (11 / 16), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (71 / 128), (9 / 16), (43 / 64), (11 / 16), (5 / 16), (21 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRRLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRRLRR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (35 / 64), (9 / 16), (43 / 64), (11 / 16), (5 / 16), (21 / 64)⟩ : Box) := by
  have hl : left (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (35 / 64), (9 / 16), (43 / 64), (11 / 16), (5 / 16), (21 / 64)⟩ : Box) 2 = (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (35 / 64), (71 / 128), (43 / 64), (11 / 16), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (35 / 64), (9 / 16), (43 / 64), (11 / 16), (5 / 16), (21 / 64)⟩ : Box) 2 = (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (71 / 128), (9 / 16), (43 / 64), (11 / 16), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (35 / 64), (9 / 16), (43 / 64), (11 / 16), (5 / 16), (21 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRRLR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (43 / 64), (11 / 16), (5 / 16), (21 / 64)⟩ : Box) := by
  have hl : left (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (43 / 64), (11 / 16), (5 / 16), (21 / 64)⟩ : Box) 1 = (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (35 / 64), (9 / 16), (43 / 64), (11 / 16), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (43 / 64), (11 / 16), (5 / 16), (21 / 64)⟩ : Box) 1 = (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (35 / 64), (9 / 16), (43 / 64), (11 / 16), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (43 / 64), (11 / 16), (5 / 16), (21 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (43 / 64), (11 / 16), (5 / 16), (21 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (43 / 64), (11 / 16), (5 / 16), (21 / 64)⟩ : Box) 0 = (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (43 / 64), (11 / 16), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (43 / 64), (11 / 16), (5 / 16), (21 / 64)⟩ : Box) 0 = (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (43 / 64), (11 / 16), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (43 / 64), (11 / 16), (5 / 16), (21 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRRRTree : Tree :=
  (Tree.split
    (Tree.witness (-53 / 192) true)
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
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-13 / 48) true)
                        (Tree.split
                          (Tree.witness (-53 / 192) true)
                          (Tree.witness (192 / 43) true)))
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.witness (-13 / 48) true)))))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.witness (-13 / 48) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (43 / 64), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (43 / 64), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (43 / 64), (11 / 16), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (43 / 64), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (43 / 64), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRRR)

public theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRR_checked : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (43 / 64), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRR
private def cover7LLRLRRRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 49) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (-64 / 47) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (-43 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-4 / 3) false)
                  (Tree.witness (-49 / 192) true))
                (Tree.witness (-15 / 64) true))
              (Tree.witness (-4 / 3) false)))
          (Tree.split
            (Tree.witness (-23 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-96 / 71) false)
                    (Tree.split
                      (Tree.witness (-1 / 4) true)
                      (Tree.split
                        (Tree.witness (-15 / 64) true)
                        (Tree.witness (-4 / 3) false))))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-47 / 192) true))
              (Tree.witness (-48 / 35) false)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-13 / 64) true)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-192 / 145) false)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-15 / 64) true)))
    (Tree.witness (-192 / 139) false))

private theorem cover7LLRLRRRRLLLL : Exterior false false false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 2 cover7LLRLRRRRLLLLTree (by decide +kernel)

private def cover7LLRLRRRRLLLRLLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-96 / 71) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 143) false)
            (Tree.split
              (Tree.witness (-96 / 73) false)
              (Tree.witness (-67 / 96) true)))
          (Tree.split
            (Tree.witness (3 / 2) false)
            (Tree.split
              (Tree.witness (-48 / 35) false)
              (Tree.witness (16 / 11) false))))
        (Tree.split
          (Tree.split
            (Tree.witness (4 / 3) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-4 / 3) false)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-48 / 37) false))
              (Tree.witness (4 / 3) false)))
          (Tree.split
            (Tree.witness (64 / 45) false)
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 35) false)
                (Tree.witness (-4 / 3) false))
              (Tree.witness (192 / 137) false)))))
      (Tree.witness (-192 / 145) false)))

private theorem cover7LLRLRRRRLLLRLLLL : Exterior false false false (⟨(-1 / 2), (-3 / 8), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (0), (1 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (-3 / 8), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (0), (1 / 4)⟩ : Box) 1 cover7LLRLRRRRLLLRLLLLTree (by decide +kernel)

private def cover7LLRLRRRRLLLRLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.witness (-192 / 143) false)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-96 / 73) false)))))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-192 / 145) false)))
          (Tree.witness (15679283 / 100000000) false))))
    (Tree.witness (-64 / 49) false))

private theorem cover7LLRLRRRRLLLRLLLRL : Exterior false false false (⟨(-3 / 8), (-1 / 4), (-1 / 4), (-1 / 8), (1 / 2), (3 / 4), (-1), (-3 / 4), (0), (1 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-3 / 8), (-1 / 4), (-1 / 4), (-1 / 8), (1 / 2), (3 / 4), (-1), (-3 / 4), (0), (1 / 4)⟩ : Box) 2 cover7LLRLRRRRLLLRLLLRLTree (by decide +kernel)

private def cover7LLRLRRRRLLLRLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-137 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-4 / 3) false)
                    (Tree.witness (-17 / 24) true))
                  (Tree.witness (192 / 127) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-96 / 71) false)
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (96 / 67) false)))
              (Tree.witness (-192 / 145) false))
            (Tree.split
              (Tree.witness (192 / 137) false)
              (Tree.split
                (Tree.witness (-17 / 24) true)
                (Tree.split
                  (Tree.witness (-71 / 96) true)
                  (Tree.witness (-32 / 23) false)))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.witness (-45 / 64) true))
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.witness (-139 / 192) true)))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-35 / 48) true)))
                    (Tree.witness (15679283 / 100000000) false))))
              (Tree.witness (-23 / 32) true))
            (Tree.witness (-47 / 64) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-47 / 64) true))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (64 / 43) false)
                    (Tree.witness (13 / 96) false)))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-96 / 71) false))
            (Tree.split
              (Tree.witness (192 / 143) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-71 / 96) true)
                  (Tree.witness (32 / 23) false))
                (Tree.split
                  (Tree.witness (-47 / 64) true)
                  (Tree.witness (192 / 143) false)))))
          (Tree.split
            (Tree.witness (13 / 96) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-35 / 48) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-3 / 4) true))))))
    (Tree.split
      (Tree.witness (-192 / 143) false)
      (Tree.split
        (Tree.witness (-71 / 96) true)
        (Tree.witness (-48 / 35) false))))

private theorem cover7LLRLRRRRLLLRLLLRR : Exterior false false false (⟨(-3 / 8), (-1 / 4), (-1 / 8), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (0), (1 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-3 / 8), (-1 / 4), (-1 / 8), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (0), (1 / 4)⟩ : Box) 2 cover7LLRLRRRRLLLRLLLRRTree (by decide +kernel)


private theorem cover7LLRLRRRRLLLRLLLR : Exterior false false false (⟨(-3 / 8), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 8), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (0), (1 / 4)⟩ : Box) 1 = (⟨(-3 / 8), (-1 / 4), (-1 / 4), (-1 / 8), (1 / 2), (3 / 4), (-1), (-3 / 4), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 8), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (0), (1 / 4)⟩ : Box) 1 = (⟨(-3 / 8), (-1 / 4), (-1 / 8), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (0), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-3 / 8), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (0), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover7LLRLRRRRLLLRLLLRL) (hr.symm ▸ cover7LLRLRRRRLLLRLLLRR)


private theorem cover7LLRLRRRRLLLRLLL : Exterior false false false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (0), (1 / 4)⟩ : Box) 0 = (⟨(-1 / 2), (-3 / 8), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (0), (1 / 4)⟩ : Box) 0 = (⟨(-3 / 8), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (0), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (0), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover7LLRLRRRRLLLRLLLL) (hr.symm ▸ cover7LLRLRRRRLLLRLLLR)

private def cover7LLRLRRRRLLLRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 35) false)
            (Tree.split
              (Tree.witness (-96 / 71) false)
              (Tree.witness (48 / 31) false)))
          (Tree.witness (48 / 29) false))
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 67) false)
            (Tree.split
              (Tree.witness (-192 / 139) false)
              (Tree.split
                (Tree.witness (192 / 125) false)
                (Tree.witness (-96 / 71) false))))
          (Tree.witness (192 / 121) false)))
      (Tree.witness (-64 / 47) false))
    (Tree.split
      (Tree.witness (32 / 21) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 71) false)
          (Tree.witness (96 / 59) false))
        (Tree.witness (-96 / 67) false))))

private theorem cover7LLRLRRRRLLLRLLRL : Exterior false false false (⟨(-1 / 2), (-3 / 8), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (-3 / 8), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) 1 cover7LLRLRRRRLLLRLLRLTree (by decide +kernel)

private def cover7LLRLRRRRLLLRLLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 139) false)
        (Tree.split
          (Tree.witness (192 / 127) false)
          (Tree.witness (-192 / 143) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (7 / 48) false)
              (Tree.split
                (Tree.witness (48 / 31) false)
                (Tree.split
                  (Tree.witness (-47 / 192) true)
                  (Tree.witness (192 / 127) false))))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-23 / 96) true)))
          (Tree.witness (-192 / 143) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-48 / 35) false)
                  (Tree.witness (48 / 31) false))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-48 / 35) false))))
              (Tree.witness (192 / 121) false))
            (Tree.split
              (Tree.witness (9 / 64) false)
              (Tree.witness (32 / 21) false)))
          (Tree.witness (-48 / 35) false))))
    (Tree.split
      (Tree.witness (192 / 121) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-49 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 35) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-192 / 139) false)
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.witness (64 / 41) false))))

private theorem cover7LLRLRRRRLLLRLLRRLLL : Exterior false false false (⟨(-3 / 8), (-1 / 4), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (-1), (-7 / 8), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(-3 / 8), (-1 / 4), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (-1), (-7 / 8), (1 / 4), (1 / 2)⟩ : Box) 4 cover7LLRLRRRRLLLRLLRRLLLTree (by decide +kernel)

private def cover7LLRLRRRRLLLRLLRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-15 / 64) true)
          (Tree.witness (-192 / 143) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 139) false)
                (Tree.witness (13 / 96) false))
              (Tree.witness (192 / 121) false))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-15 / 64) true)))
          (Tree.witness (-48 / 35) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-48 / 35) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (192 / 125) false)
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-192 / 137) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.witness (64 / 41) false))
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (192 / 125) false)
          (Tree.split
            (Tree.witness (3 / 2) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-15 / 64) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (64 / 43) false)))
              (Tree.witness (-1638027 / 6250000) true)))))))

private theorem cover7LLRLRRRRLLLRLLRRLLR : Exterior false false false (⟨(-3 / 8), (-1 / 4), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (-7 / 8), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(-3 / 8), (-1 / 4), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (-7 / 8), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) 4 cover7LLRLRRRRLLLRLLRRLLRTree (by decide +kernel)


private theorem cover7LLRLRRRRLLLRLLRRLL : Exterior false false false (⟨(-3 / 8), (-1 / 4), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (-1), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-3 / 8), (-1 / 4), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (-1), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) 3 = (⟨(-3 / 8), (-1 / 4), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (-1), (-7 / 8), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 8), (-1 / 4), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (-1), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) 3 = (⟨(-3 / 8), (-1 / 4), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (-7 / 8), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-3 / 8), (-1 / 4), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (-1), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover7LLRLRRRRLLLRLLRRLLL) (hr.symm ▸ cover7LLRLRRRRLLLRLLRRLLR)

private def cover7LLRLRRRRLLLRLLRRLRTree : Tree :=
  (Tree.witness (-192 / 137) false)

private theorem cover7LLRLRRRRLLLRLLRRLR : Exterior false false false (⟨(-3 / 8), (-1 / 4), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(-3 / 8), (-1 / 4), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) 3 cover7LLRLRRRRLLLRLLRRLRTree (by decide +kernel)


private theorem cover7LLRLRRRRLLLRLLRRL : Exterior false false false (⟨(-3 / 8), (-1 / 4), (-1 / 4), (-1 / 8), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-3 / 8), (-1 / 4), (-1 / 4), (-1 / 8), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) 2 = (⟨(-3 / 8), (-1 / 4), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (-1), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 8), (-1 / 4), (-1 / 4), (-1 / 8), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) 2 = (⟨(-3 / 8), (-1 / 4), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-3 / 8), (-1 / 4), (-1 / 4), (-1 / 8), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover7LLRLRRRRLLLRLLRRLL) (hr.symm ▸ cover7LLRLRRRRLLLRLLRRLR)

private def cover7LLRLRRRRLLLRLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (3 / 2) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 43) true)
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (25000000 / 5300587) true)))
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 139) false)
                  (Tree.witness (192 / 41) true))
                (Tree.split
                  (Tree.witness (-32 / 23) false)
                  (Tree.witness (192 / 127) false))))
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.witness (192 / 43) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (3 / 2) false)
              (Tree.witness (-24 / 17) false))
            (Tree.witness (64 / 43) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (96 / 65) false)
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (48 / 31) false))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (3 / 2) false)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-48 / 35) false)
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.split
                        (Tree.witness (1 / 8) false)
                        (Tree.witness (-71 / 96) true))))
                  (Tree.split
                    (Tree.witness (32 / 21) false)
                    (Tree.split
                      (Tree.witness (-64 / 45) false)
                      (Tree.witness (3 / 2) false))))
                (Tree.split
                  (Tree.witness (1 / 8) false)
                  (Tree.split
                    (Tree.witness (192 / 131) false)
                    (Tree.witness (25 / 192) false)))))
            (Tree.split
              (Tree.witness (192 / 133) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 131) false)
                    (Tree.witness (-3 / 4) true))
                  (Tree.witness (32 / 7) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (24 / 17) false)
                    (Tree.witness (-143 / 192) true))
                  (Tree.witness (96 / 65) false))))))
        (Tree.witness (32 / 21) false)))
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 137) false)
        (Tree.split
          (Tree.witness (64 / 41) false)
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 31) false)
              (Tree.witness (-64 / 47) false))
            (Tree.witness (192 / 43) true))))
      (Tree.split
        (Tree.witness (-64 / 45) false)
        (Tree.split
          (Tree.witness (96 / 65) false)
          (Tree.split
            (Tree.witness (-96 / 67) false)
            (Tree.witness (24 / 17) false))))))

private theorem cover7LLRLRRRRLLLRLLRRR : Exterior false false false (⟨(-3 / 8), (-1 / 4), (-1 / 8), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(-3 / 8), (-1 / 4), (-1 / 8), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) 2 cover7LLRLRRRRLLLRLLRRRTree (by decide +kernel)


private theorem cover7LLRLRRRRLLLRLLRR : Exterior false false false (⟨(-3 / 8), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-3 / 8), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) 1 = (⟨(-3 / 8), (-1 / 4), (-1 / 4), (-1 / 8), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 8), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) 1 = (⟨(-3 / 8), (-1 / 4), (-1 / 8), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-3 / 8), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover7LLRLRRRRLLLRLLRRL) (hr.symm ▸ cover7LLRLRRRRLLLRLLRRR)


private theorem cover7LLRLRRRRLLLRLLR : Exterior false false false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 2), (-3 / 8), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) 0 = (⟨(-3 / 8), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover7LLRLRRRRLLLRLLRL) (hr.symm ▸ cover7LLRLRRRRLLLRLLRR)


private theorem cover7LLRLRRRRLLLRLL : Exterior false false false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (0), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (0), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (0), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover7LLRLRRRRLLLRLLL) (hr.symm ▸ cover7LLRLRRRRLLLRLLR)

private def cover7LLRLRRRRLLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 47) false)
                (Tree.split
                  (Tree.witness (64 / 49) false)
                  (Tree.witness (-4 / 3) false)))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-96 / 71) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 73) false)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (96 / 73) false)))
            (Tree.split
              (Tree.witness (64 / 47) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 73) false)
                  (Tree.witness (-192 / 139) false))
                (Tree.witness (96 / 71) false))))
          (Tree.witness (96 / 79) false))
        (Tree.split
          (Tree.witness (-64 / 47) false)
          (Tree.split
            (Tree.witness (192 / 163) false)
            (Tree.split
              (Tree.witness (64 / 51) false)
              (Tree.split
                (Tree.witness (-192 / 139) false)
                (Tree.witness (64 / 51) false)))))))
    (Tree.split
      (Tree.witness (25 / 192) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (25 / 192) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (64 / 49) false))
                    (Tree.witness (15679283 / 100000000) false))))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-139 / 192) true)
            (Tree.split
              (Tree.witness (-192 / 139) false)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-73 / 96) true))))
          (Tree.witness (23 / 192) false)))))

private theorem cover7LLRLRRRRLLLRLRL : Exterior false false false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4)⟩ : Box) 0 cover7LLRLRRRRLLLRLRLTree (by decide +kernel)

private def cover7LLRLRRRRLLLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-23 / 96) true)
              (Tree.witness (96 / 67) false))
            (Tree.split
              (Tree.witness (-47 / 192) true)
              (Tree.split
                (Tree.witness (-11 / 48) true)
                (Tree.witness (-192 / 139) false))))
          (Tree.witness (-47 / 192) true))
        (Tree.witness (-47 / 192) true))
      (Tree.witness (-96 / 67) false))
    (Tree.split
      (Tree.witness (192 / 149) false)
      (Tree.split
        (Tree.witness (-192 / 131) false)
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 149) false)
            (Tree.split
              (Tree.witness (-64 / 45) false)
              (Tree.witness (192 / 149) false)))
          (Tree.witness (192 / 143) false)))))

private theorem cover7LLRLRRRRLLLRLRRL : Exterior false false false (⟨(-1 / 2), (-3 / 8), (-1 / 4), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (-3 / 8), (-1 / 4), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2)⟩ : Box) 1 cover7LLRLRRRRLLLRLRRLTree (by decide +kernel)

private def cover7LLRLRRRRLLLRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (-15 / 64) true)
              (Tree.witness (-24 / 17) false)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-25 / 96) true))
      (Tree.witness (-49 / 192) true))
    (Tree.split
      (Tree.witness (-96 / 67) false)
      (Tree.split
        (Tree.witness (7 / 64) false)
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover7LLRLRRRRLLLRLRRRL : Exterior false false false (⟨(-3 / 8), (-1 / 4), (-1 / 4), (-1 / 8), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(-3 / 8), (-1 / 4), (-1 / 4), (-1 / 8), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2)⟩ : Box) 2 cover7LLRLRRRRLLLRLRRRLTree (by decide +kernel)

private def cover7LLRLRRRRLLLRLRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 67) false)
              (Tree.witness (-7 / 32) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 137) false)
                (Tree.witness (96 / 65) false))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (32 / 23) false))))
          (Tree.witness (192 / 139) false))
        (Tree.split
          (Tree.witness (23 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (192 / 127) false))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 8) false)
                (Tree.witness (64 / 45) false))
              (Tree.witness (11 / 96) false)))))
      (Tree.split
        (Tree.witness (192 / 127) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-15 / 64) true)
            (Tree.split
              (Tree.witness (192 / 131) false)
              (Tree.witness (-47 / 192) true)))
          (Tree.witness (96 / 65) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (32 / 25) false))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.witness (48 / 35) false)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (48 / 37) false)))))

private theorem cover7LLRLRRRRLLLRLRRRRL : Exterior false false false (⟨(-3 / 8), (-1 / 4), (-1 / 8), (0), (1 / 2), (5 / 8), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(-3 / 8), (-1 / 4), (-1 / 8), (0), (1 / 2), (5 / 8), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2)⟩ : Box) 3 cover7LLRLRRRRLLLRLRRRRLTree (by decide +kernel)

private def cover7LLRLRRRRLLLRLRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-64 / 45) false)
        (Tree.split
          (Tree.witness (-192 / 137) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-24 / 17) false)
                (Tree.split
                  (Tree.witness (-24 / 17) false)
                  (Tree.split
                    (Tree.witness (-24 / 17) false)
                    (Tree.witness (-3 / 4) true))))
              (Tree.split
                (Tree.witness (11 / 96) false)
                (Tree.split
                  (Tree.witness (-192 / 133) false)
                  (Tree.witness (7 / 64) false))))
            (Tree.witness (-32 / 23) false))))
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 67) false)
          (Tree.witness (192 / 133) false))
        (Tree.split
          (Tree.witness (-96 / 65) false)
          (Tree.split
            (Tree.witness (32 / 23) false)
            (Tree.witness (-96 / 67) false)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 133) false)
          (Tree.split
            (Tree.witness (192 / 157) false)
            (Tree.witness (-24 / 17) false)))
        (Tree.witness (11 / 96) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1 / 4) true)
            (Tree.witness (-64 / 45) false))
          (Tree.witness (96 / 73) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-1 / 4) true)
            (Tree.witness (-192 / 133) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 137) false)
                  (Tree.witness (19 / 192) false))
                (Tree.witness (192 / 133) false))
              (Tree.witness (5 / 48) false))
            (Tree.witness (-64 / 43) false))))))

private theorem cover7LLRLRRRRLLLRLRRRRR : Exterior false false false (⟨(-3 / 8), (-1 / 4), (-1 / 8), (0), (5 / 8), (3 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(-3 / 8), (-1 / 4), (-1 / 8), (0), (5 / 8), (3 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2)⟩ : Box) 3 cover7LLRLRRRRLLLRLRRRRRTree (by decide +kernel)


private theorem cover7LLRLRRRRLLLRLRRRR : Exterior false false false (⟨(-3 / 8), (-1 / 4), (-1 / 8), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-3 / 8), (-1 / 4), (-1 / 8), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2)⟩ : Box) 2 = (⟨(-3 / 8), (-1 / 4), (-1 / 8), (0), (1 / 2), (5 / 8), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 8), (-1 / 4), (-1 / 8), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2)⟩ : Box) 2 = (⟨(-3 / 8), (-1 / 4), (-1 / 8), (0), (5 / 8), (3 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-3 / 8), (-1 / 4), (-1 / 8), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover7LLRLRRRRLLLRLRRRRL) (hr.symm ▸ cover7LLRLRRRRLLLRLRRRRR)


private theorem cover7LLRLRRRRLLLRLRRR : Exterior false false false (⟨(-3 / 8), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-3 / 8), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2)⟩ : Box) 1 = (⟨(-3 / 8), (-1 / 4), (-1 / 4), (-1 / 8), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 8), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2)⟩ : Box) 1 = (⟨(-3 / 8), (-1 / 4), (-1 / 8), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-3 / 8), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover7LLRLRRRRLLLRLRRRL) (hr.symm ▸ cover7LLRLRRRRLLLRLRRRR)


private theorem cover7LLRLRRRRLLLRLRR : Exterior false false false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 2), (-3 / 8), (-1 / 4), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2)⟩ : Box) 0 = (⟨(-3 / 8), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover7LLRLRRRRLLLRLRRL) (hr.symm ▸ cover7LLRLRRRRLLLRLRRR)


private theorem cover7LLRLRRRRLLLRLR : Exterior false false false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (0), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (0), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (0), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover7LLRLRRRRLLLRLRL) (hr.symm ▸ cover7LLRLRRRRLLLRLRR)


private theorem cover7LLRLRRRRLLLRL : Exterior false false false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover7LLRLRRRRLLLRLL) (hr.symm ▸ cover7LLRLRRRRLLLRLR)

private def cover7LLRLRRRRLLLRRTree : Tree :=
  (Tree.split
    (Tree.witness (-48 / 35) false)
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 143) false)
        (Tree.split
          (Tree.witness (-192 / 145) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-4 / 3) false)
              (Tree.split
                (Tree.witness (-71 / 96) true)
                (Tree.witness (-48 / 35) false)))
            (Tree.witness (-71 / 96) true))))
      (Tree.witness (-96 / 67) false)))

private theorem cover7LLRLRRRRLLLRR : Exterior false false false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (3 / 4), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (3 / 4), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 3 cover7LLRLRRRRLLLRRTree (by decide +kernel)


private theorem cover7LLRLRRRRLLLR : Exterior false false false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (3 / 4), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover7LLRLRRRRLLLRL) (hr.symm ▸ cover7LLRLRRRRLLLRR)


private theorem cover7LLRLRRRRLLL : Exterior false false false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover7LLRLRRRRLLLL) (hr.symm ▸ cover7LLRLRRRRLLLR)

public theorem cover7LLRLRRRRLLL_checked : Exterior false false false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := cover7LLRLRRRRLLL

end CFM.Six.PhaseCover
