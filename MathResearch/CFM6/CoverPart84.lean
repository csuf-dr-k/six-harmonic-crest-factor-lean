module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover3LLRRLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 9) true)
            (Tree.split
              (Tree.witness (7 / 8) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (27 / 32) false)
                  (Tree.witness (-192 / 25) true))
                (Tree.witness (-48 / 5) true))))
          (Tree.witness (-48 / 5) true))
        (Tree.witness (-96 / 11) true))
      (Tree.split
        (Tree.witness (175 / 192) false)
        (Tree.witness (-64 / 7) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 23) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (-133 / 192) true)
                    (Tree.witness (-32 / 3) true)))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.witness (-32 / 3) true)
            (Tree.split
              (Tree.split
                (Tree.witness (4) false)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 7) true)
            (Tree.split
              (Tree.witness (-32 / 3) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-127 / 192) true)
                  (Tree.witness (13 / 64) false))
                (Tree.witness (-133 / 192) true))))
          (Tree.witness (-12) true)))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-32 / 3) true)
            (Tree.witness (-43 / 64) true))
          (Tree.witness (-64 / 5) true)))))

private theorem cover3LLRRLRRLLL : Exterior true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 0 cover3LLRRLRRLLLTree (by decide +kernel)

private def cover3LLRRLRRLLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (13 / 16) false)
        (Tree.split
          (Tree.split
            (Tree.witness (51 / 64) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (53 / 64) false)
                  (Tree.witness (-139 / 192) true))
                (Tree.witness (-137 / 192) true))
              (Tree.witness (19 / 24) false)))
          (Tree.witness (161 / 192) false)))
      (Tree.witness (19 / 24) false))
    (Tree.witness (73 / 96) false))

private theorem cover3LLRRLRRLLRLLL : Exterior true false false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 cover3LLRRLRRLLRLLLTree (by decide +kernel)

private def cover3LLRRLRRLLRLLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-96 / 11) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 5) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-145 / 192) true)
                    (Tree.witness (51 / 64) false))
                  (Tree.witness (-12) true))
                (Tree.witness (-71 / 96) true))
              (Tree.witness (-143 / 192) true)))
          (Tree.witness (-64 / 5) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 5) true)
            (Tree.split
              (Tree.witness (-32 / 3) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-149 / 192) true)
                    (Tree.witness (-64 / 5) true))
                  (Tree.witness (-25 / 192) true))
                (Tree.witness (-145 / 192) true))))
          (Tree.witness (-32 / 3) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-47 / 64) true)
          (Tree.witness (-32 / 3) true))
        (Tree.witness (-96 / 7) true))))

private theorem cover3LLRRLRRLLRLLRLL : Exterior true false false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) 0 cover3LLRRLRRLLRLLRLLTree (by decide +kernel)

private def cover3LLRRLRRLLRLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 23) true)
            (Tree.split
              (Tree.split
                (Tree.witness (151 / 192) false)
                (Tree.witness (-29 / 192) true))
              (Tree.split
                (Tree.witness (-3 / 4) true)
                (Tree.split
                  (Tree.witness (-19 / 24) true)
                  (Tree.witness (151 / 192) false)))))
          (Tree.split
            (Tree.split
              (Tree.witness (-11 / 64) true)
              (Tree.split
                (Tree.witness (145 / 192) false)
                (Tree.witness (-11 / 64) true)))
            (Tree.split
              (Tree.witness (-11 / 64) true)
              (Tree.witness (-19 / 24) true))))
        (Tree.witness (145 / 192) false))
      (Tree.split
        (Tree.witness (-7 / 48) true)
        (Tree.split
          (Tree.witness (-48 / 5) true)
          (Tree.witness (-17 / 96) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (155 / 192) false)
            (Tree.witness (-151 / 192) true))
          (Tree.witness (-19 / 24) true))
        (Tree.witness (145 / 192) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 17) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1 / 6) true)
              (Tree.witness (-53 / 64) true))
            (Tree.witness (-79 / 96) true)))
        (Tree.split
          (Tree.witness (-64 / 7) true)
          (Tree.split
            (Tree.witness (-64 / 7) true)
            (Tree.split
              (Tree.split
                (Tree.witness (145 / 192) false)
                (Tree.witness (-11 / 64) true))
              (Tree.witness (-192 / 17) true)))))))

private theorem cover3LLRRLRRLLRLLRLRL : Exterior true false false (⟨(-1 / 2), (-3 / 8), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (-3 / 8), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 1 cover3LLRRLRRLLRLLRLRLTree (by decide +kernel)

private def cover3LLRRLRRLLRLLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-145 / 192) true)
                (Tree.split
                  (Tree.witness (-19 / 24) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-7 / 48) true)
                      (Tree.witness (-37 / 48) true))
                    (Tree.witness (-37 / 48) true))))
              (Tree.witness (-151 / 192) true))
            (Tree.witness (-151 / 192) true))
          (Tree.witness (-19 / 24) true))
        (Tree.witness (151 / 192) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1 / 6) true)
              (Tree.witness (-49 / 64) true))
            (Tree.witness (-37 / 48) true))
          (Tree.witness (-11 / 64) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-31 / 192) true)
                  (Tree.witness (49 / 64) false))
                (Tree.witness (-11 / 64) true))
              (Tree.witness (-192 / 17) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 11) true)
                    (Tree.witness (-11 / 64) true))
                  (Tree.witness (192 / 59) false))
                (Tree.witness (-31 / 192) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-149 / 192) true)
                  (Tree.witness (19 / 24) false))
                (Tree.split
                  (Tree.witness (-3 / 4) true)
                  (Tree.witness (-96 / 7) true)))))
          (Tree.split
            (Tree.witness (-1 / 6) true)
            (Tree.split
              (Tree.witness (-3 / 16) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-157 / 192) true)
                  (Tree.witness (3 / 4) false))
                (Tree.witness (-35 / 192) true)))))))
    (Tree.split
      (Tree.split
        (Tree.witness (-77 / 96) true)
        (Tree.witness (25 / 32) false))
      (Tree.split
        (Tree.witness (-155 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-32 / 3) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-37 / 48) true)
                (Tree.witness (-16) true))
              (Tree.witness (-77 / 96) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (37 / 48) false)
                (Tree.split
                  (Tree.witness (-157 / 192) true)
                  (Tree.witness (49 / 64) false)))
              (Tree.witness (-13 / 16) true))
            (Tree.witness (-13 / 16) true))))))

private theorem cover3LLRRLRRLLRLLRLRR : Exterior true false false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) :=
  check_sound true false false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 1 cover3LLRRLRRLLRLLRLRRTree (by decide +kernel)


private theorem cover3LLRRLRRLLRLLRLR : Exterior true false false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 0 = (⟨(-1 / 2), (-3 / 8), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 0 = (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 0 (hl.symm ▸ cover3LLRRLRRLLRLLRLRL) (hr.symm ▸ cover3LLRRLRRLLRLLRLRR)


private theorem cover3LLRRLRRLLRLLRL : Exterior true false false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) 4 = (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) 4 = (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) 4 (hl.symm ▸ cover3LLRRLRRLLRLLRLL) (hr.symm ▸ cover3LLRRLRRLLRLLRLR)

private def cover3LLRRLRRLLRLLRRTree : Tree :=
  (Tree.split
    (Tree.witness (-192 / 17) true)
    (Tree.split
      (Tree.witness (73 / 96) false)
      (Tree.split
        (Tree.split
          (Tree.witness (47 / 64) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 13) true)
              (Tree.witness (143 / 192) false))
            (Tree.witness (47 / 64) false)))
        (Tree.split
          (Tree.witness (47 / 64) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-12) true)
              (Tree.witness (143 / 192) false))
            (Tree.witness (47 / 64) false))))))

private theorem cover3LLRRLRRLLRLLRR : Exterior true false false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) 4 cover3LLRRLRRLLRLLRRTree (by decide +kernel)


private theorem cover3LLRRLRRLLRLLR : Exterior true false false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 = (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 = (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 (hl.symm ▸ cover3LLRRLRRLLRLLRL) (hr.symm ▸ cover3LLRRLRRLLRLLRR)


private theorem cover3LLRRLRRLLRLL : Exterior true false false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 = (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 = (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 (hl.symm ▸ cover3LLRRLRRLLRLLL) (hr.symm ▸ cover3LLRRLRRLLRLLR)

private def cover3LLRRLRRLLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (157 / 192) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 17) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-35 / 48) true)
              (Tree.witness (-64 / 5) true))
            (Tree.witness (-37 / 48) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (51 / 64) false)
              (Tree.split
                (Tree.witness (-13 / 16) true)
                (Tree.witness (51 / 64) false)))
            (Tree.witness (-155 / 192) true))
          (Tree.witness (-77 / 96) true)))
      (Tree.split
        (Tree.witness (-12) true)
        (Tree.witness (37 / 48) false))))

private theorem cover3LLRRLRRLLRLR : Exterior true false false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 cover3LLRRLRRLLRLRTree (by decide +kernel)


private theorem cover3LLRRLRRLLRL : Exterior true false false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 = (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 = (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 (hl.symm ▸ cover3LLRRLRRLLRLL) (hr.symm ▸ cover3LLRRLRRLLRLR)

private def cover3LLRRLRRLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-131 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (149 / 192) false)
            (Tree.witness (-143 / 192) true))
          (Tree.witness (-37 / 48) true))
        (Tree.witness (-149 / 192) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (19 / 24) false)
        (Tree.witness (-65 / 96) true))
      (Tree.witness (149 / 192) false)))

private theorem cover3LLRRLRRLLRRLL : Exterior true false false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 cover3LLRRLRRLLRRLLTree (by decide +kernel)

private def cover3LLRRLRRLLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-71 / 96) true)
            (Tree.split
              (Tree.witness (192 / 53) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 19) false)
                  (Tree.witness (-71 / 96) true))
                (Tree.witness (-143 / 192) true))))
          (Tree.split
            (Tree.witness (3 / 16) false)
            (Tree.witness (192 / 59) false)))
        (Tree.split
          (Tree.witness (-47 / 64) true)
          (Tree.split
            (Tree.witness (-149 / 192) true)
            (Tree.split
              (Tree.witness (-32 / 3) true)
              (Tree.witness (-3 / 4) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-71 / 96) true)
          (Tree.witness (17 / 96) false))
        (Tree.witness (-149 / 192) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-155 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-3 / 4) true)
                    (Tree.split
                      (Tree.witness (-151 / 192) true)
                      (Tree.witness (37 / 48) false)))
                  (Tree.witness (-25 / 32) true))
                (Tree.witness (-151 / 192) true))
              (Tree.witness (-151 / 192) true)))
          (Tree.split
            (Tree.witness (-155 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-25 / 32) true)
                      (Tree.witness (192 / 59) false))
                    (Tree.split
                      (Tree.witness (-49 / 64) true)
                      (Tree.witness (192 / 59) false)))
                  (Tree.witness (-3 / 4) true))
                (Tree.witness (-49 / 64) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-17 / 96) true)
                  (Tree.witness (-157 / 192) true))
                (Tree.witness (-79 / 96) true)))))
        (Tree.witness (-77 / 96) true))
      (Tree.witness (-155 / 192) true)))

private theorem cover3LLRRLRRLLRRLRL : Exterior true false false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) 4 cover3LLRRLRRLLRRLRLTree (by decide +kernel)

private def cover3LLRRLRRLLRRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (16 / 5) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (37 / 48) false)
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 29) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (3) false)
                  (Tree.split
                    (Tree.witness (47 / 64) false)
                    (Tree.witness (32 / 11) false)))
                (Tree.split
                  (Tree.witness (192 / 65) false)
                  (Tree.split
                    (Tree.witness (-149 / 192) true)
                    (Tree.split
                      (Tree.witness (-157 / 192) true)
                      (Tree.witness (192 / 61) false))))))
            (Tree.witness (16 / 5) false)))
        (Tree.split
          (Tree.witness (49 / 64) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 11) true)
                (Tree.witness (-49 / 64) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-49 / 64) true)
                    (Tree.split
                      (Tree.witness (-13 / 16) true)
                      (Tree.witness (47 / 64) false)))
                  (Tree.witness (-13 / 16) true))
                (Tree.witness (-13 / 16) true)))
            (Tree.witness (3) false))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-3 / 4) true)
            (Tree.witness (192 / 61) false))
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 29) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 65) false)
                  (Tree.witness (-157 / 192) true))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (192 / 59) false)))
        (Tree.split
          (Tree.witness (-49 / 64) true)
          (Tree.split
            (Tree.witness (-155 / 192) true)
            (Tree.witness (3) false))))))

private theorem cover3LLRRLRRLLRRLRR : Exterior true false false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) 4 cover3LLRRLRRLLRRLRRTree (by decide +kernel)


private theorem cover3LLRRLRRLLRRLR : Exterior true false false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 = (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 = (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 (hl.symm ▸ cover3LLRRLRRLLRRLRL) (hr.symm ▸ cover3LLRRLRRLLRRLRR)


private theorem cover3LLRRLRRLLRRL : Exterior true false false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 = (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 = (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 (hl.symm ▸ cover3LLRRLRRLLRRLL) (hr.symm ▸ cover3LLRRLRRLLRRLR)

private def cover3LLRRLRRLLRRRTree : Tree :=
  (Tree.split
    (Tree.witness (-23 / 32) true)
    (Tree.split
      (Tree.witness (-149 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 11) true)
          (Tree.witness (-71 / 96) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-73 / 96) true)
              (Tree.split
                (Tree.witness (-77 / 96) true)
                (Tree.witness (149 / 192) false)))
            (Tree.witness (-155 / 192) true))
          (Tree.witness (-155 / 192) true)))))

private theorem cover3LLRRLRRLLRRR : Exterior true false false (⟨(-1 / 4), (0), (-1 / 4), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 4), (0), (-1 / 4), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 cover3LLRRLRRLLRRRTree (by decide +kernel)


private theorem cover3LLRRLRRLLRR : Exterior true false false (⟨(-1 / 4), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 = (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 = (⟨(-1 / 4), (0), (-1 / 4), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 4), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 (hl.symm ▸ cover3LLRRLRRLLRRL) (hr.symm ▸ cover3LLRRLRRLLRRR)


private theorem cover3LLRRLRRLLR : Exterior true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 = (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 = (⟨(-1 / 4), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 (hl.symm ▸ cover3LLRRLRRLLRL) (hr.symm ▸ cover3LLRRLRRLLRR)


private theorem cover3LLRRLRRLL : Exterior true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover3LLRRLRRLLL) (hr.symm ▸ cover3LLRRLRRLLR)

private def cover3LLRRLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-96 / 7) true)
      (Tree.split
        (Tree.witness (192 / 53) false)
        (Tree.witness (-192 / 7) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (137 / 192) false)
          (Tree.witness (192 / 61) false))
        (Tree.split
          (Tree.witness (137 / 192) false)
          (Tree.witness (-192 / 7) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 59) false)
              (Tree.witness (67 / 96) false))
            (Tree.witness (3 / 4) false))
          (Tree.witness (96 / 31) false))
        (Tree.split
          (Tree.witness (49 / 64) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-24) true)
              (Tree.split
                (Tree.witness (35 / 48) false)
                (Tree.witness (-143 / 192) true)))
            (Tree.split
              (Tree.witness (-192 / 7) true)
              (Tree.split
                (Tree.witness (11 / 16) false)
                (Tree.witness (96 / 35) false))))))))

private theorem cover3LLRRLRRLR : Exterior true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) 4 cover3LLRRLRRLRTree (by decide +kernel)


private theorem cover3LLRRLRRL : Exterior true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover3LLRRLRRLL) (hr.symm ▸ cover3LLRRLRRLR)

private def cover3LLRRLRRRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-192 / 17) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 19) true)
            (Tree.split
              (Tree.witness (-12) true)
              (Tree.witness (19 / 96) false)))
          (Tree.witness (-12) true))
        (Tree.split
          (Tree.witness (5 / 24) false)
          (Tree.witness (-96 / 7) true)))
      (Tree.witness (-96 / 5) true)))

private theorem cover3LLRRLRRRLL : Exterior true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 0 cover3LLRRLRRRLLTree (by decide +kernel)

private def cover3LLRRLRRRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-32 / 3) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (13 / 64) false)
                  (Tree.split
                    (Tree.witness (-7 / 48) true)
                    (Tree.witness (35 / 192) false)))
                (Tree.witness (-192 / 17) true))
              (Tree.witness (-96 / 5) true))
            (Tree.witness (-96 / 7) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-11 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-12) true)
                  (Tree.witness (-11 / 64) true))
                (Tree.witness (-64 / 5) true))
              (Tree.witness (-1 / 6) true)))
          (Tree.split
            (Tree.witness (-5 / 32) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-25 / 32) true)
                (Tree.split
                  (Tree.witness (-192 / 13) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-3 / 16) true)
                      (Tree.split
                        (Tree.witness (-77 / 96) true)
                        (Tree.witness (-35 / 192) true)))
                    (Tree.split
                      (Tree.witness (-17 / 96) true)
                      (Tree.witness (-5 / 6) true)))))
              (Tree.split
                (Tree.witness (-1 / 6) true)
                (Tree.split
                  (Tree.witness (-16) true)
                  (Tree.witness (-3 / 16) true)))))))
      (Tree.split
        (Tree.witness (-192 / 17) true)
        (Tree.split
          (Tree.witness (-96 / 7) true)
          (Tree.split
            (Tree.witness (192 / 65) false)
            (Tree.witness (-24) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 5) true)
        (Tree.witness (-35 / 192) true))
      (Tree.split
        (Tree.witness (-64 / 5) true)
        (Tree.split
          (Tree.witness (-192 / 11) true)
          (Tree.split
            (Tree.witness (-37 / 192) true)
            (Tree.witness (-192 / 7) true))))))

private theorem cover3LLRRLRRRLRLL : Exterior true false false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 cover3LLRRLRRRLRLLTree (by decide +kernel)

private def cover3LLRRLRRRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-16) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-51 / 64) true)
                (Tree.witness (-64 / 5) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 7) true)
                  (Tree.witness (-5 / 6) true))
                (Tree.witness (-96 / 7) true)))
            (Tree.split
              (Tree.witness (-19 / 24) true)
              (Tree.split
                (Tree.witness (-27 / 32) true)
                (Tree.witness (-16) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-49 / 64) true)
              (Tree.split
                (Tree.witness (-5 / 6) true)
                (Tree.split
                  (Tree.witness (-192 / 13) true)
                  (Tree.witness (-155 / 192) true))))
            (Tree.witness (-5 / 6) true))))
      (Tree.witness (-96 / 5) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 11) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-9 / 64) true)
            (Tree.witness (-48) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-155 / 192) true)
                (Tree.witness (-192 / 5) true))
              (Tree.witness (-1 / 6) true))
            (Tree.split
              (Tree.witness (-77 / 96) true)
              (Tree.split
                (Tree.witness (-55 / 64) true)
                (Tree.witness (-192 / 5) true))))))
      (Tree.witness (-64 / 3) true)))

private theorem cover3LLRRLRRRLRLR : Exterior true false false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 cover3LLRRLRRRLRLRTree (by decide +kernel)


private theorem cover3LLRRLRRRLRL : Exterior true false false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 = (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 = (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 (hl.symm ▸ cover3LLRRLRRRLRLL) (hr.symm ▸ cover3LLRRLRRRLRLR)

private def cover3LLRRLRRRLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (37 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-3 / 4) true)
              (Tree.witness (-16) true))
            (Tree.witness (35 / 192) false)))
        (Tree.witness (11 / 64) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-19 / 24) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-11 / 64) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-51 / 64) true)
                        (Tree.witness (96 / 31) false))
                      (Tree.witness (-1 / 6) true)))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-17 / 96) true)))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.witness (-37 / 48) true)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (1 / 6) false)
                (Tree.witness (-155 / 192) true)))))
        (Tree.witness (15679283 / 100000000) false)))
    (Tree.split
      (Tree.witness (192 / 61) false)
      (Tree.split
        (Tree.split
          (Tree.witness (32 / 11) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 7) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-77 / 96) true)
                        (Tree.witness (64 / 21) false))
                      (Tree.witness (48 / 17) false))
                    (Tree.split
                      (Tree.witness (-77 / 96) true)
                      (Tree.split
                        (Tree.witness (-5 / 6) true)
                        (Tree.witness (-64 / 3) true))))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-155 / 192) true)
                      (Tree.split
                        (Tree.witness (-161 / 192) true)
                        (Tree.witness (3) false)))
                    (Tree.witness (-161 / 192) true))))
              (Tree.witness (64 / 21) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 3) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-37 / 192) true)
                    (Tree.witness (-32) true))
                  (Tree.split
                    (Tree.witness (96 / 35) false)
                    (Tree.witness (-155 / 192) true))))
              (Tree.witness (-64) true))))
        (Tree.split
          (Tree.witness (32 / 11) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-25 / 32) true)
              (Tree.witness (64 / 21) false))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (3) false)))))))

private theorem cover3LLRRLRRRLRRLL : Exterior true false false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 cover3LLRRLRRRLRRLLTree (by decide +kernel)

private def cover3LLRRLRRRLRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (1 / 6) false)
    (Tree.split
      (Tree.split
        (Tree.witness (-96 / 5) true)
        (Tree.witness (17 / 96) false))
      (Tree.split
        (Tree.split
          (Tree.witness (8 / 3) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-24) true)
                (Tree.witness (-3 / 16) true))
              (Tree.witness (-192 / 5) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-48) true))))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover3LLRRLRRRLRRLR : Exterior true false false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (3 / 4), (1), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (3 / 4), (1), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 cover3LLRRLRRRLRRLRTree (by decide +kernel)


private theorem cover3LLRRLRRRLRRL : Exterior true false false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 = (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 = (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (3 / 4), (1), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 (hl.symm ▸ cover3LLRRLRRRLRRLL) (hr.symm ▸ cover3LLRRLRRRLRRLR)

private def cover3LLRRLRRRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-71 / 96) true)
              (Tree.split
                (Tree.witness (-19 / 24) true)
                (Tree.witness (-192 / 13) true)))
            (Tree.witness (-151 / 192) true))
          (Tree.witness (-19 / 24) true))
        (Tree.witness (-5 / 6) true))
      (Tree.split
        (Tree.witness (-64 / 3) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-149 / 192) true)
                (Tree.witness (-32) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 11) true)
                  (Tree.witness (-155 / 192) true))
                (Tree.witness (-24) true)))
            (Tree.split
              (Tree.witness (-19 / 24) true)
              (Tree.witness (-48) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-51 / 64) true)
              (Tree.split
                (Tree.witness (-5 / 6) true)
                (Tree.witness (96 / 35) false)))
            (Tree.witness (-27 / 32) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 5) true)
          (Tree.witness (35 / 192) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-51 / 64) true)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-55 / 64) true))
          (Tree.witness (-55 / 64) true)))
      (Tree.split
        (Tree.witness (-24) true)
        (Tree.split
          (Tree.witness (-96) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (192 / 71) false))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.witness (-79 / 96) true)
              (Tree.split
                (Tree.witness (-83 / 96) true)
                (Tree.witness (-96) true))))))))

private theorem cover3LLRRLRRRLRRR : Exterior true false false (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 cover3LLRRLRRRLRRRTree (by decide +kernel)


private theorem cover3LLRRLRRRLRR : Exterior true false false (⟨(-1 / 4), (0), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 = (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 = (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 4), (0), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 (hl.symm ▸ cover3LLRRLRRRLRRL) (hr.symm ▸ cover3LLRRLRRRLRRR)


private theorem cover3LLRRLRRRLR : Exterior true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 = (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 = (⟨(-1 / 4), (0), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 (hl.symm ▸ cover3LLRRLRRRLRL) (hr.symm ▸ cover3LLRRLRRRLRR)


private theorem cover3LLRRLRRRL : Exterior true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover3LLRRLRRRLL) (hr.symm ▸ cover3LLRRLRRRLR)

private def cover3LLRRLRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (-16) true)
    (Tree.split
      (Tree.witness (-24) true)
      (Tree.split
        (Tree.witness (3) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 11) true)
              (Tree.split
                (Tree.witness (-24) true)
                (Tree.split
                  (Tree.witness (192 / 65) false)
                  (Tree.witness (-192) true))))
            (Tree.witness (-64) true))
          (Tree.witness (-64) true)))))

private theorem cover3LLRRLRRRR : Exterior true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (-1), (0)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (-1), (0)⟩ : Box) 4 cover3LLRRLRRRRTree (by decide +kernel)


private theorem cover3LLRRLRRR : Exterior true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover3LLRRLRRRL) (hr.symm ▸ cover3LLRRLRRRR)


private theorem cover3LLRRLRR : Exterior true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover3LLRRLRRL) (hr.symm ▸ cover3LLRRLRRR)

public theorem cover3LLRRLRR_checked : Exterior true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) := cover3LLRRLRR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-50000000 / 38852541) false)
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (147 / 256), (295 / 512), (65 / 256), (131 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (147 / 256), (295 / 512), (65 / 256), (131 / 512)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  Tree.localLeaf
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  Tree.localLeaf
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-50000000 / 18699419) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  Tree.localLeaf
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  Tree.localLeaf
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-50000000 / 38852541) false))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  Tree.localLeaf
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-50000000 / 18699419) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  Tree.localLeaf
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  Tree.localLeaf
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-50000000 / 38852541) false))))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.witness (-192 / 149) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRLRLL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-395 / 1024), (263 / 512), (33 / 64), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-395 / 1024), (263 / 512), (33 / 64), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRLRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              Tree.localLeaf
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (25000000 / 5300587) true)))))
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
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-60607241 / 100000000) true))))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRLRLRLL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (263 / 512), (527 / 1024), (147 / 256), (589 / 1024), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (263 / 512), (527 / 1024), (147 / 256), (589 / 1024), (131 / 512), (33 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRLRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRLRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              Tree.localLeaf
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.split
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
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-50000000 / 38852541) false))))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-192 / 149) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRLRLRLR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (263 / 512), (527 / 1024), (589 / 1024), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (263 / 512), (527 / 1024), (589 / 1024), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRLRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRLRLRL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (263 / 512), (527 / 1024), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (263 / 512), (527 / 1024), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) 3 = (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (263 / 512), (527 / 1024), (147 / 256), (589 / 1024), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (263 / 512), (527 / 1024), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) 3 = (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (263 / 512), (527 / 1024), (589 / 1024), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (263 / 512), (527 / 1024), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRLRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.witness (-50000000 / 38852541) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRLRLRR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (527 / 1024), (33 / 64), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (527 / 1024), (33 / 64), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRLRLR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (263 / 512), (33 / 64), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (263 / 512), (33 / 64), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) 2 = (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (263 / 512), (527 / 1024), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (263 / 512), (33 / 64), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) 2 = (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (527 / 1024), (33 / 64), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (263 / 512), (33 / 64), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRLRL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) 1 = (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-395 / 1024), (263 / 512), (33 / 64), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) 1 = (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (263 / 512), (33 / 64), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  Tree.localLeaf
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  Tree.localLeaf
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
                  Tree.localLeaf
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  Tree.localLeaf
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  Tree.localLeaf
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true))))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-50000000 / 38852541) false)))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRLRRL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-99 / 256), (-395 / 1024), (263 / 512), (33 / 64), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-99 / 256), (-395 / 1024), (263 / 512), (33 / 64), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRLRRRTree : Tree :=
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
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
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

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRLRRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (263 / 512), (33 / 64), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (263 / 512), (33 / 64), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRLRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) 1 = (⟨(-183 / 1024), (-91 / 512), (-99 / 256), (-395 / 1024), (263 / 512), (33 / 64), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) 1 = (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (263 / 512), (33 / 64), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRLR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) 0 = (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) 0 = (⟨(-183 / 1024), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (147 / 256), (295 / 512), (65 / 256), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (147 / 256), (295 / 512), (65 / 256), (33 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (147 / 256), (295 / 512), (65 / 256), (131 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (147 / 256), (295 / 512), (65 / 256), (33 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (147 / 256), (295 / 512), (65 / 256), (33 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-50000000 / 38852541) false)
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRRL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.witness (-50000000 / 38852541) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRRRLL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-395 / 1024), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-395 / 1024), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRRRLRLLTree : Tree :=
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
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.witness (-60607241 / 100000000) true)))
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
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.witness (-50000000 / 38852541) false)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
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
                    (Tree.witness (-50000000 / 38852541) false)))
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
                    (Tree.witness (-60607241 / 100000000) true))))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (-1638027 / 6250000) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRRRLRLL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (263 / 512), (527 / 1024), (295 / 512), (591 / 1024), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (263 / 512), (527 / 1024), (295 / 512), (591 / 1024), (131 / 512), (33 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRRRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRRRLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-50000000 / 38852541) false)
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-192 / 149) false))
          (Tree.witness (-50000000 / 38852541) false)))
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 149) false)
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
                    (Tree.witness (-50000000 / 38852541) false))))
              (Tree.witness (-1638027 / 6250000) true))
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
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-192 / 149) false)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRRRLRLR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (263 / 512), (527 / 1024), (591 / 1024), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (263 / 512), (527 / 1024), (591 / 1024), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRRRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRRRLRL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (263 / 512), (527 / 1024), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (263 / 512), (527 / 1024), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 3 = (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (263 / 512), (527 / 1024), (295 / 512), (591 / 1024), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (263 / 512), (527 / 1024), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 3 = (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (263 / 512), (527 / 1024), (591 / 1024), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (263 / 512), (527 / 1024), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRRRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRRRLRRTree : Tree :=
  (Tree.witness (-50000000 / 38852541) false)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRRRLRR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (527 / 1024), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (527 / 1024), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRRRLR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 2 = (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (263 / 512), (527 / 1024), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 2 = (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (527 / 1024), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRRRL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 1 = (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-395 / 1024), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 1 = (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-1638027 / 6250000) true)))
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
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-50000000 / 18699419) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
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
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRRRRLL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-99 / 256), (-395 / 1024), (263 / 512), (527 / 1024), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-99 / 256), (-395 / 1024), (263 / 512), (527 / 1024), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-50000000 / 18699419) true)))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-50000000 / 38852541) false))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRRRRLR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-99 / 256), (-395 / 1024), (527 / 1024), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-99 / 256), (-395 / 1024), (527 / 1024), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRRRRL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-99 / 256), (-395 / 1024), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-99 / 256), (-395 / 1024), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 2 = (⟨(-183 / 1024), (-91 / 512), (-99 / 256), (-395 / 1024), (263 / 512), (527 / 1024), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-99 / 256), (-395 / 1024), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 2 = (⟨(-183 / 1024), (-91 / 512), (-99 / 256), (-395 / 1024), (527 / 1024), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-99 / 256), (-395 / 1024), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRRRRRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-60607241 / 100000000) true)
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
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))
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
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRRRRRLL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (263 / 512), (527 / 1024), (295 / 512), (591 / 1024), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (263 / 512), (527 / 1024), (295 / 512), (591 / 1024), (131 / 512), (33 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRRRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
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
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-1638027 / 6250000) true)))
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
              (Tree.witness (-1638027 / 6250000) true)))))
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
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRRRRRLR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (263 / 512), (527 / 1024), (591 / 1024), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (263 / 512), (527 / 1024), (591 / 1024), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRRRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRRRRRL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (263 / 512), (527 / 1024), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (263 / 512), (527 / 1024), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 3 = (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (263 / 512), (527 / 1024), (295 / 512), (591 / 1024), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (263 / 512), (527 / 1024), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 3 = (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (263 / 512), (527 / 1024), (591 / 1024), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (263 / 512), (527 / 1024), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRRRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-192 / 149) false))
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRRRRRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (527 / 1024), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (527 / 1024), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRRRRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 2 = (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (263 / 512), (527 / 1024), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 2 = (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (527 / 1024), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRRRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 1 = (⟨(-183 / 1024), (-91 / 512), (-99 / 256), (-395 / 1024), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 1 = (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRRR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 0 = (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 0 = (⟨(-183 / 1024), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 3 = (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (147 / 256), (295 / 512), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 3 = (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLRR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLR_checked : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLR
private def cover5LLRRRRRRRLRLLRRLRRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 143) false)
          (Tree.split
            (Tree.witness (-192 / 67) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 145) false)
                    (Tree.split
                      (Tree.witness (-55 / 192) true)
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-4 / 3) false)
                            (Tree.witness (-29 / 96) true))
                          (Tree.split
                            (Tree.witness (-4 / 3) false)
                            (Tree.witness (-1638027 / 6250000) true)))
                        (Tree.witness (-192 / 145) false))))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-96 / 71) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-192 / 143) false))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-4 / 3) false)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 143) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-4 / 3) false))))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.witness (-32 / 11) true))

private theorem cover5LLRRRRRRRLRLLRRLRRLRRL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 2 cover5LLRRRRRRRLRLLRRLRRLRRLTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLRRLRRLRRL_checked : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := cover5LLRRRRRRRLRLLRRLRRLRRL
private def cover5LLRRRRRRRLRRLRLTree : Tree :=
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
                          (Tree.witness (-64 / 49) false)
                          (Tree.witness (-131 / 192) true))
                        (Tree.witness (-11 / 16) true)))
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.split
                        (Tree.witness (-192 / 143) false)
                        (Tree.witness (15679283 / 100000000) false))))
                  (Tree.witness (-133 / 192) true))
                (Tree.witness (-45 / 64) true))
              (Tree.witness (-17 / 24) true)))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (9 / 64) false)
                (Tree.witness (-45 / 64) true))
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (-137 / 192) true))
      (Tree.witness (-35 / 48) true))
    (Tree.witness (-47 / 64) true))

private theorem cover5LLRRRRRRRLRRLRL : Exterior false true false (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (3 / 4), (1), (0), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (3 / 4), (1), (0), (1 / 4)⟩ : Box) 0 cover5LLRRRRRRRLRRLRLTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRRLRL_checked : Exterior false true false (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (3 / 4), (1), (0), (1 / 4)⟩ : Box) := cover5LLRRRRRRRLRRLRL
private def cover5LLRRRRRRRRRRLRLRLRLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-31 / 96) true)
          (Tree.split
            (Tree.witness (-61 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-5 / 16) true)
                (Tree.split
                  (Tree.witness (-1 / 3) true)
                  (Tree.witness (96 / 23) true)))
              (Tree.witness (-17 / 48) true))))
        (Tree.witness (48 / 11) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-61 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-61 / 192) true)
                (Tree.split
                  (Tree.witness (-1 / 3) true)
                  (Tree.witness (64 / 15) true)))
              (Tree.witness (-17 / 48) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-11 / 32) true)
                  (Tree.witness (-127 / 192) true))
                (Tree.witness (-2 / 3) true))
              (Tree.witness (-35 / 96) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-21 / 64) true)
                  (Tree.witness (192 / 47) true))
                (Tree.split
                  (Tree.witness (-31 / 96) true)
                  (Tree.witness (-131 / 192) true)))
              (Tree.witness (-17 / 48) true))))
        (Tree.witness (96 / 23) true)))
    (Tree.witness (-23 / 64) true))

private theorem cover5LLRRRRRRRRRRLRLRLRLLLLLL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (1 / 2), (5 / 8)⟩ : Box) 4 cover5LLRRRRRRRRRRLRLRLRLLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRRRRLRLRLRLLLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-5 / 16) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-59 / 192) true)
            (Tree.split
              (Tree.witness (-21 / 64) true)
              (Tree.witness (192 / 47) true)))
          (Tree.witness (-11 / 32) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-29 / 96) true)
            (Tree.split
              (Tree.witness (-31 / 96) true)
              (Tree.split
                (Tree.witness (-59 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (4) true)
                      (Tree.witness (-131 / 192) true))
                    (Tree.witness (-31 / 96) true))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-5 / 16) true)
                        (Tree.witness (-65 / 96) true))
                      (Tree.witness (-131 / 192) true))
                    (Tree.witness (-31 / 96) true))))))
          (Tree.witness (-65 / 192) true))))
    (Tree.witness (192 / 47) true))

private theorem cover5LLRRRRRRRRRRLRLRLRLLLLLRLL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (1 / 2), (9 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (1 / 2), (9 / 16)⟩ : Box) 1 cover5LLRRRRRRRRRRLRLRLRLLLLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRRRRLRLRLRLLLLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-5 / 16) true)
            (Tree.split
              (Tree.witness (-21 / 64) true)
              (Tree.witness (192 / 47) true)))
          (Tree.witness (-11 / 32) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-59 / 192) true)
            (Tree.split
              (Tree.witness (-31 / 96) true)
              (Tree.split
                (Tree.witness (-59 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-131 / 192) true)
                    (Tree.witness (-31 / 96) true))
                  (Tree.split
                    (Tree.witness (-131 / 192) true)
                    (Tree.witness (-31 / 96) true))))))
          (Tree.witness (-65 / 192) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-31 / 96) true)
              (Tree.split
                (Tree.witness (192 / 47) true)
                (Tree.witness (-43 / 64) true)))
            (Tree.split
              (Tree.witness (-61 / 192) true)
              (Tree.witness (-131 / 192) true)))
          (Tree.witness (-11 / 32) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-61 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-43 / 64) true)
                    (Tree.witness (-21 / 64) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-29 / 96) true)
                      (Tree.witness (-11 / 16) true))
                    (Tree.witness (-31 / 96) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-133 / 192) true)
                    (Tree.witness (-31 / 96) true))
                  (Tree.split
                    (Tree.witness (-133 / 192) true)
                    (Tree.witness (-61 / 192) true)))))
            (Tree.split
              (Tree.witness (-5 / 16) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-65 / 96) true)
                  (Tree.split
                    (Tree.witness (-67 / 96) true)
                    (Tree.witness (-61 / 192) true)))
                (Tree.witness (-133 / 192) true))))
          (Tree.witness (-1 / 3) true))))
    (Tree.split
      (Tree.witness (96 / 23) true)
      (Tree.split
        (Tree.witness (192 / 47) true)
        (Tree.split
          (Tree.split
            (Tree.witness (4) true)
            (Tree.witness (-67 / 96) true))
          (Tree.witness (4) true)))))

private theorem cover5LLRRRRRRRRRRLRLRLRLLLLLRLR : Exterior false true false (⟨(-3 / 32), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (1 / 2), (9 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 32), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (1 / 2), (9 / 16)⟩ : Box) 1 cover5LLRRRRRRRRRRLRLRLRLLLLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRRRRLRLRLRLLLLLRL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (1 / 2), (9 / 16)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (1 / 2), (9 / 16)⟩ : Box) 0 = (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (1 / 2), (9 / 16)⟩ : Box) 0 = (⟨(-3 / 32), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (1 / 2), (9 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRRRRLRLRLRLLLLLRLL) (hr.symm ▸ cover5LLRRRRRRRRRRLRLRLRLLLLLRLR)

private def cover5LLRRRRRRRRRRLRLRLRLLLLLRRTree : Tree :=
  (Tree.witness (-65 / 192) true)

private theorem cover5LLRRRRRRRRRRLRLRLRLLLLLRR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (9 / 16), (5 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (9 / 16), (5 / 8)⟩ : Box) 0 cover5LLRRRRRRRRRRLRLRLRLLLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRRRRLRLRLRLLLLLR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) 4 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) 4 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (9 / 16), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRRRRLRLRLRLLLLLRL) (hr.symm ▸ cover5LLRRRRRRRRRRLRLRLRLLLLLRR)


private theorem cover5LLRRRRRRRRRRLRLRLRLLLLL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) 3 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) 3 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRRRRLRLRLRLLLLLL) (hr.symm ▸ cover5LLRRRRRRRRRRLRLRLRLLLLLR)

private def cover5LLRRRRRRRRRRLRLRLRLLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-65 / 192) true)
                  (Tree.witness (64 / 15) true))
                (Tree.witness (-31 / 48) true))
              (Tree.witness (-35 / 96) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-21 / 64) true)
                  (Tree.witness (192 / 47) true))
                (Tree.split
                  (Tree.witness (-31 / 96) true)
                  (Tree.witness (-43 / 64) true)))
              (Tree.witness (-17 / 48) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-35 / 96) true))
            (Tree.split
              (Tree.witness (-21 / 32) true)
              (Tree.witness (-67 / 192) true))))
        (Tree.split
          (Tree.witness (96 / 23) true)
          (Tree.witness (-125 / 192) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-71 / 192) true))
            (Tree.split
              (Tree.witness (-43 / 64) true)
              (Tree.witness (-67 / 192) true)))
          (Tree.witness (-2 / 3) true))
        (Tree.witness (-43 / 64) true)))
    (Tree.witness (-23 / 64) true))

private theorem cover5LLRRRRRRRRRRLRLRLRLLLLRL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (3 / 4), (13 / 16), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (3 / 4), (13 / 16), (1 / 2), (5 / 8)⟩ : Box) 4 cover5LLRRRRRRRRRRLRLRLRLLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRRRRLRLRLRLLLLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-61 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 47) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 47) true)
                    (Tree.witness (-65 / 96) true))
                  (Tree.witness (-21 / 64) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-131 / 192) true)
                  (Tree.witness (-31 / 96) true))
                (Tree.split
                  (Tree.witness (-131 / 192) true)
                  (Tree.witness (-61 / 192) true)))))
          (Tree.split
            (Tree.witness (-5 / 16) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-2 / 3) true)
                (Tree.split
                  (Tree.witness (-11 / 16) true)
                  (Tree.witness (-31 / 96) true)))
              (Tree.witness (-131 / 192) true))))
        (Tree.witness (-65 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-5 / 16) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-5 / 16) true)
                      (Tree.witness (-43 / 64) true))
                    (Tree.witness (-43 / 64) true))
                  (Tree.witness (-31 / 96) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-5 / 16) true)
                      (Tree.witness (4) true))
                    (Tree.split
                      (Tree.witness (-5 / 16) true)
                      (Tree.witness (-131 / 192) true)))
                  (Tree.witness (-31 / 96) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-131 / 192) true)
                  (Tree.witness (-61 / 192) true))
                (Tree.split
                  (Tree.witness (-65 / 96) true)
                  (Tree.witness (-5 / 16) true)))))
          (Tree.split
            (Tree.witness (-59 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-11 / 16) true)
                  (Tree.witness (-61 / 192) true))
                (Tree.split
                  (Tree.witness (-11 / 16) true)
                  (Tree.witness (-61 / 192) true)))
              (Tree.witness (-131 / 192) true))))
        (Tree.witness (-1 / 3) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-131 / 192) true)
                  (Tree.witness (-65 / 192) true))
                (Tree.witness (-32 / 23) false))
              (Tree.witness (-43 / 64) true))
            (Tree.witness (-65 / 96) true))
          (Tree.witness (-131 / 192) true))
        (Tree.witness (-1 / 3) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-32 / 23) false)
          (Tree.witness (-65 / 96) true))
        (Tree.witness (-31 / 96) true))))

private theorem cover5LLRRRRRRRRRRLRLRLRLLLLRRLLL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (11 / 16), (3 / 4), (13 / 16), (7 / 8), (1 / 2), (9 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (11 / 16), (3 / 4), (13 / 16), (7 / 8), (1 / 2), (9 / 16)⟩ : Box) 2 cover5LLRRRRRRRRRRLRLRLRLLLLRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRRRRLRLRLRLLLLRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (4) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 47) true)
              (Tree.witness (-65 / 96) true))
            (Tree.witness (-131 / 192) true))
          (Tree.witness (-11 / 16) true))
        (Tree.witness (4) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-133 / 192) true)
        (Tree.split
          (Tree.witness (4) true)
          (Tree.witness (-131 / 192) true)))
      (Tree.split
        (Tree.witness (-133 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 47) true)
                (Tree.split
                  (Tree.witness (-127 / 192) true)
                  (Tree.witness (-1 / 3) true)))
              (Tree.split
                (Tree.witness (-2 / 3) true)
                (Tree.split
                  (Tree.witness (-11 / 16) true)
                  (Tree.witness (-21 / 64) true))))
            (Tree.witness (192 / 47) true))
          (Tree.witness (-43 / 64) true)))))

private theorem cover5LLRRRRRRRRRRLRLRLRLLLLRRLLR : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (11 / 16), (3 / 4), (13 / 16), (7 / 8), (1 / 2), (9 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (11 / 16), (3 / 4), (13 / 16), (7 / 8), (1 / 2), (9 / 16)⟩ : Box) 2 cover5LLRRRRRRRRRRLRLRLRLLLLRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRRRRLRLRLRLLLLRRLL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (13 / 16), (7 / 8), (1 / 2), (9 / 16)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (13 / 16), (7 / 8), (1 / 2), (9 / 16)⟩ : Box) 1 = (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (11 / 16), (3 / 4), (13 / 16), (7 / 8), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (13 / 16), (7 / 8), (1 / 2), (9 / 16)⟩ : Box) 1 = (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (11 / 16), (3 / 4), (13 / 16), (7 / 8), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (13 / 16), (7 / 8), (1 / 2), (9 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRRRRLRLRLRLLLLRRLLL) (hr.symm ▸ cover5LLRRRRRRRRRRLRLRLRLLLLRRLLR)

private def cover5LLRRRRRRRRRRLRLRLRLLLLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-2 / 3) true)
          (Tree.witness (-1 / 3) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-5 / 16) true)
                (Tree.witness (-131 / 192) true))
              (Tree.witness (-11 / 16) true))
            (Tree.witness (-133 / 192) true))
          (Tree.witness (-21 / 64) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-31 / 96) true)
            (Tree.witness (-131 / 192) true)))
        (Tree.split
          (Tree.witness (-67 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-65 / 192) true)
              (Tree.witness (-65 / 96) true))
            (Tree.witness (-131 / 192) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-45 / 64) true)
          (Tree.split
            (Tree.witness (192 / 47) true)
            (Tree.witness (-133 / 192) true)))
        (Tree.split
          (Tree.witness (-45 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (4) true)
                (Tree.witness (-131 / 192) true))
              (Tree.witness (-11 / 16) true))
            (Tree.witness (-133 / 192) true))))
      (Tree.witness (-67 / 96) true)))

private theorem cover5LLRRRRRRRRRRLRLRLRLLLLRRLR : Exterior false true false (⟨(-3 / 32), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (13 / 16), (7 / 8), (1 / 2), (9 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 32), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (13 / 16), (7 / 8), (1 / 2), (9 / 16)⟩ : Box) 1 cover5LLRRRRRRRRRRLRLRLRLLLLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRRRRLRLRLRLLLLRRL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (13 / 16), (7 / 8), (1 / 2), (9 / 16)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (13 / 16), (7 / 8), (1 / 2), (9 / 16)⟩ : Box) 0 = (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (13 / 16), (7 / 8), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (13 / 16), (7 / 8), (1 / 2), (9 / 16)⟩ : Box) 0 = (⟨(-3 / 32), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (13 / 16), (7 / 8), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (13 / 16), (7 / 8), (1 / 2), (9 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRRRRLRLRLRLLLLRRLL) (hr.symm ▸ cover5LLRRRRRRRRRRLRLRLRLLLLRRLR)

private def cover5LLRRRRRRRRRRLRLRLRLLLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-23 / 64) true)
      (Tree.split
        (Tree.witness (-65 / 192) true)
        (Tree.split
          (Tree.witness (-65 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-21 / 64) true)
              (Tree.split
                (Tree.witness (-67 / 192) true)
                (Tree.witness (192 / 47) true)))
            (Tree.witness (-35 / 96) true)))))
    (Tree.split
      (Tree.witness (-23 / 64) true)
      (Tree.split
        (Tree.witness (-21 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1 / 3) true)
              (Tree.witness (-11 / 16) true))
            (Tree.witness (-73 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-67 / 192) true)
                (Tree.witness (-65 / 96) true))
              (Tree.witness (-131 / 192) true))
            (Tree.witness (-71 / 192) true))))))

private theorem cover5LLRRRRRRRRRRLRLRLRLLLLRRR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (13 / 16), (7 / 8), (9 / 16), (5 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (13 / 16), (7 / 8), (9 / 16), (5 / 8)⟩ : Box) 0 cover5LLRRRRRRRRRRLRLRLRLLLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRRRRLRLRLRLLLLRR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (13 / 16), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (13 / 16), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) 4 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (13 / 16), (7 / 8), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (13 / 16), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) 4 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (13 / 16), (7 / 8), (9 / 16), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (13 / 16), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRRRRLRLRLRLLLLRRL) (hr.symm ▸ cover5LLRRRRRRRRRRLRLRLRLLLLRRR)


private theorem cover5LLRRRRRRRRRRLRLRLRLLLLR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) 3 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (3 / 4), (13 / 16), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) 3 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (13 / 16), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRRRRLRLRLRLLLLRL) (hr.symm ▸ cover5LLRRRRRRRRRRLRLRLRLLLLRR)


private theorem cover5LLRRRRRRRRRRLRLRLRLLLL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) 2 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) 2 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRRRRLRLRLRLLLLL) (hr.symm ▸ cover5LLRRRRRRRRRRLRLRLRLLLLR)

private def cover5LLRRRRRRRRRRLRLRLRLLLRTree : Tree :=
  (Tree.split
    (Tree.witness (64 / 15) true)
    (Tree.split
      (Tree.witness (96 / 23) true)
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 47) true)
          (Tree.witness (-45 / 64) true))
        (Tree.witness (192 / 47) true))))

private theorem cover5LLRRRRRRRRRRLRLRLRLLLR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) 2 cover5LLRRRRRRRRRRLRLRLRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRRRRLRLRLRLLL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) 1 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) 1 = (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRRRRLRLRLRLLLL) (hr.symm ▸ cover5LLRRRRRRRRRRLRLRLRLLLR)

private def cover5LLRRRRRRRRRRLRLRLRLLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 47) true)
                (Tree.witness (-65 / 96) true))
              (Tree.witness (-23 / 64) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-21 / 64) true)
                  (Tree.witness (-2 / 3) true))
                (Tree.witness (-43 / 64) true))
              (Tree.witness (-67 / 192) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-35 / 96) true))
            (Tree.split
              (Tree.witness (-11 / 16) true)
              (Tree.witness (-11 / 32) true))))
        (Tree.split
          (Tree.witness (64 / 15) true)
          (Tree.witness (-131 / 192) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-17 / 48) true))
            (Tree.split
              (Tree.witness (-133 / 192) true)
              (Tree.witness (-1 / 3) true)))
          (Tree.witness (-11 / 16) true))
        (Tree.witness (-133 / 192) true)))
    (Tree.split
      (Tree.witness (-17 / 48) true)
      (Tree.split
        (Tree.witness (-71 / 192) true)
        (Tree.witness (192 / 49) true))))

private theorem cover5LLRRRRRRRRRRLRLRLRLLRLLL : Exterior false true false (⟨(-1 / 16), (0), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 16), (0), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (1 / 2), (5 / 8)⟩ : Box) 4 cover5LLRRRRRRRRRRLRLRLRLLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRRRRLRLRLRLLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-31 / 96) true)
                  (Tree.split
                    (Tree.witness (192 / 47) true)
                    (Tree.witness (-11 / 16) true)))
                (Tree.split
                  (Tree.witness (-5 / 16) true)
                  (Tree.witness (-133 / 192) true)))
              (Tree.witness (-65 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-61 / 192) true)
                  (Tree.split
                    (Tree.witness (7 / 64) false)
                    (Tree.witness (-131 / 192) true)))
                (Tree.witness (19 / 192) false))
              (Tree.witness (-1 / 3) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-131 / 192) true)
              (Tree.witness (-1 / 3) true))
            (Tree.split
              (Tree.witness (-43 / 64) true)
              (Tree.witness (-31 / 96) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 47) true)
            (Tree.split
              (Tree.witness (-11 / 16) true)
              (Tree.witness (192 / 47) true)))
          (Tree.split
            (Tree.witness (-131 / 192) true)
            (Tree.split
              (Tree.witness (-137 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 47) true)
                    (Tree.witness (-67 / 96) true))
                  (Tree.witness (-45 / 64) true))
                (Tree.witness (-45 / 64) true))))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-133 / 192) true)
              (Tree.witness (-31 / 96) true))
            (Tree.witness (19 / 192) false))
          (Tree.witness (-65 / 96) true))
        (Tree.witness (-133 / 192) true)))
    (Tree.split
      (Tree.witness (-31 / 96) true)
      (Tree.split
        (Tree.witness (-17 / 48) true)
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 47) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-21 / 64) true)
                (Tree.witness (5 / 48) false))
              (Tree.witness (-17 / 48) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-11 / 16) true)
              (Tree.witness (-71 / 192) true))
            (Tree.split
              (Tree.witness (-65 / 96) true)
              (Tree.witness (-23 / 64) true)))))))

private theorem cover5LLRRRRRRRRRRLRLRLRLLRLLR : Exterior false true false (⟨(-1 / 16), (0), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 16), (0), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) 4 cover5LLRRRRRRRRRRLRLRLRLLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRRRRLRLRLRLLRLL : Exterior false true false (⟨(-1 / 16), (0), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 16), (0), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) 3 = (⟨(-1 / 16), (0), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 16), (0), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) 3 = (⟨(-1 / 16), (0), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 16), (0), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRRRRLRLRLRLLRLLL) (hr.symm ▸ cover5LLRRRRRRRRRRLRLRLRLLRLLR)

private def cover5LLRRRRRRRRRRLRLRLRLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-65 / 96) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-37 / 96) true)
          (Tree.split
            (Tree.witness (-17 / 48) true)
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.witness (-73 / 192) true)
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-43 / 64) true)
              (Tree.split
                (Tree.witness (-17 / 24) true)
                (Tree.split
                  (Tree.witness (-5 / 16) true)
                  (Tree.witness (-133 / 192) true))))
            (Tree.witness (-67 / 96) true))
          (Tree.witness (-17 / 24) true))
        (Tree.witness (-17 / 24) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-17 / 48) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-43 / 64) true)
                (Tree.witness (-3 / 8) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-67 / 192) true)
                    (Tree.witness (-133 / 192) true))
                  (Tree.witness (-133 / 192) true))
                (Tree.witness (-35 / 96) true)))
            (Tree.split
              (Tree.witness (-127 / 192) true)
              (Tree.split
                (Tree.witness (-45 / 64) true)
                (Tree.witness (-35 / 96) true)))))
        (Tree.split
          (Tree.witness (-65 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-65 / 96) true)
              (Tree.split
                (Tree.witness (-17 / 24) true)
                (Tree.witness (-23 / 64) true)))
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover5LLRRRRRRRRRRLRLRLRLLRLR : Exterior false true false (⟨(-1 / 16), (0), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 16), (0), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) 3 cover5LLRRRRRRRRRRLRLRLRLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRRRRLRLRLRLLRL : Exterior false true false (⟨(-1 / 16), (0), (-1 / 4), (-3 / 16), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 16), (0), (-1 / 4), (-3 / 16), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) 2 = (⟨(-1 / 16), (0), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 16), (0), (-1 / 4), (-3 / 16), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) 2 = (⟨(-1 / 16), (0), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 16), (0), (-1 / 4), (-3 / 16), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRRRRLRLRLRLLRLL) (hr.symm ▸ cover5LLRRRRRRRRRRLRLRLRLLRLR)

private def cover5LLRRRRRRRRRRLRLRLRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (96 / 23) true)
      (Tree.split
        (Tree.witness (-11 / 16) true)
        (Tree.witness (192 / 47) true)))
    (Tree.split
      (Tree.witness (-65 / 96) true)
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 47) true)
              (Tree.witness (-45 / 64) true))
            (Tree.witness (-17 / 24) true))
          (Tree.witness (-17 / 24) true)))))

private theorem cover5LLRRRRRRRRRRLRLRLRLLRR : Exterior false true false (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) 2 cover5LLRRRRRRRRRRLRLRLRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRRRRLRLRLRLLR : Exterior false true false (⟨(-1 / 16), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 16), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) 1 = (⟨(-1 / 16), (0), (-1 / 4), (-3 / 16), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 16), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) 1 = (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 16), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRRRRLRLRLRLLRL) (hr.symm ▸ cover5LLRRRRRRRRRRLRLRLRLLRR)


private theorem cover5LLRRRRRRRRRRLRLRLRLL : Exterior false true false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) 0 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) 0 = (⟨(-1 / 16), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRRRRLRLRLRLLL) (hr.symm ▸ cover5LLRRRRRRRRRRLRLRLRLLR)

private def cover5LLRRRRRRRRRRLRLRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-73 / 192) true)
      (Tree.witness (96 / 23) true))
    (Tree.split
      (Tree.witness (-73 / 192) true)
      (Tree.witness (96 / 25) true)))

private theorem cover5LLRRRRRRRRRRLRLRLRLR : Exterior false true false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (5 / 8), (3 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (5 / 8), (3 / 4)⟩ : Box) 0 cover5LLRRRRRRRRRRLRLRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRRRRLRLRLRL : Exterior false true false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (3 / 4)⟩ : Box) 4 = (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (3 / 4)⟩ : Box) 4 = (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (3 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRRRRLRLRLRLL) (hr.symm ▸ cover5LLRRRRRRRRRRLRLRLRLR)

public theorem cover5LLRRRRRRRRRRLRLRLRL_checked : Exterior false true false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (3 / 4)⟩ : Box) := cover5LLRRRRRRRRRRLRLRLRL

end CFM.Six.PhaseCover
