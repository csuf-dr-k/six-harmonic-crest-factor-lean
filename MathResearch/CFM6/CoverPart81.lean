module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover3LLRLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-24 / 7) true)
        (Tree.witness (-32 / 23) false))
      (Tree.witness (-192 / 59) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 41) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-32 / 7) true)
            (Tree.witness (-1 / 6) true))
          (Tree.split
            (Tree.witness (-192 / 131) false)
            (Tree.split
              (Tree.witness (-24 / 17) false)
              (Tree.witness (-11 / 64) true)))))
      (Tree.witness (-48 / 13) true)))

private theorem cover3LLRLRLLL : Exterior true false false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 cover3LLRLRLLLTree (by decide +kernel)

private def cover3LLRLRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-9 / 64) true)
              (Tree.witness (-192 / 65) true))
            (Tree.witness (-7 / 48) true))
          (Tree.witness (-31 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-11 / 96) true)
                  (Tree.witness (-96 / 71) false))
                (Tree.witness (-96 / 71) false))
              (Tree.witness (-64 / 45) false))
            (Tree.split
              (Tree.witness (-25 / 192) true)
              (Tree.witness (-16 / 11) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-9 / 64) true)
              (Tree.witness (192 / 91) false))
            (Tree.witness (-5 / 32) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-29 / 192) true)
              (Tree.split
                (Tree.witness (-192 / 61) true)
                (Tree.witness (-96 / 67) false)))
            (Tree.witness (-11 / 64) true))
          (Tree.witness (-11 / 64) true))
        (Tree.split
          (Tree.witness (-64 / 45) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-5 / 32) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-31 / 192) true)
                  (Tree.witness (-192 / 133) false))
                (Tree.witness (-96 / 65) false)))
            (Tree.witness (-11 / 64) true)))))
    (Tree.split
      (Tree.witness (-64 / 19) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 29) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 59) true)
                (Tree.split
                  (Tree.witness (-11 / 64) true)
                  (Tree.split
                    (Tree.witness (-64 / 19) true)
                    (Tree.witness (-35 / 192) true))))
              (Tree.witness (77 / 192) false))
            (Tree.witness (-32 / 9) true)))
        (Tree.split
          (Tree.witness (-192 / 125) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 25) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-64 / 43) false)
                    (Tree.split
                      (Tree.witness (192 / 97) false)
                      (Tree.witness (-35 / 192) true)))
                  (Tree.witness (-64 / 43) false)))
              (Tree.witness (-4) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-32 / 9) true)
                (Tree.witness (-32 / 21) false))
              (Tree.witness (-48 / 13) true)))))))

private theorem cover3LLRLRLLRL : Exterior true false false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 cover3LLRLRLLRLTree (by decide +kernel)

private def cover3LLRLRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-35 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-31 / 192) true)
              (Tree.witness (-192 / 53) true))
            (Tree.witness (-35 / 192) true))
          (Tree.witness (-35 / 192) true)))
      (Tree.witness (-11 / 64) true))
    (Tree.split
      (Tree.witness (-4) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-4) true)
          (Tree.witness (-7 / 32) true))
        (Tree.split
          (Tree.witness (-48 / 29) false)
          (Tree.split
            (Tree.witness (-64 / 15) true)
            (Tree.witness (-23 / 96) true))))))

private theorem cover3LLRLRLLRR : Exterior true false false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) 4 cover3LLRLRLLRRTree (by decide +kernel)


private theorem cover3LLRLRLLR : Exterior true false false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover3LLRLRLLRL) (hr.symm ▸ cover3LLRLRLLRR)


private theorem cover3LLRLRLL : Exterior true false false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover3LLRLRLLL) (hr.symm ▸ cover3LLRLRLLR)

private def cover3LLRLRLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-96 / 67) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 45) false)
            (Tree.split
              (Tree.witness (-192 / 137) false)
              (Tree.witness (-192 / 35) true)))
          (Tree.split
            (Tree.witness (-192 / 133) false)
            (Tree.split
              (Tree.witness (-83 / 96) true)
              (Tree.split
                (Tree.witness (-53 / 64) true)
                (Tree.witness (-167 / 192) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (-32 / 23) false)
            (Tree.split
              (Tree.witness (-53 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-96 / 67) false)
                      (Tree.witness (-1 / 6) true))
                    (Tree.witness (-155 / 192) true))
                  (Tree.witness (-64 / 43) false))
                (Tree.witness (-16 / 11) false))))
          (Tree.witness (-3 / 2) false)))
      (Tree.witness (-48 / 31) false)))

private theorem cover3LLRLRLRL : Exterior true false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 cover3LLRLRLRLTree (by decide +kernel)

private def cover3LLRLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-24 / 17) false)
          (Tree.split
            (Tree.witness (64 / 29) false)
            (Tree.split
              (Tree.split
                (Tree.witness (16 / 7) false)
                (Tree.witness (-1 / 8) true))
              (Tree.witness (-96 / 65) false))))
        (Tree.witness (-79 / 96) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 139) false)
          (Tree.split
            (Tree.witness (-24 / 17) false)
            (Tree.split
              (Tree.witness (-13 / 96) true)
              (Tree.witness (-96 / 67) false))))
        (Tree.witness (-27 / 32) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-3 / 2) false)
          (Tree.witness (48 / 25) false))
        (Tree.witness (-96 / 61) false))
      (Tree.witness (-64 / 41) false)))

private theorem cover3LLRLRLRRL : Exterior true false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 cover3LLRLRLRRLTree (by decide +kernel)

private def cover3LLRLRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-7 / 48) true)
                  (Tree.witness (-161 / 192) true))
                (Tree.split
                  (Tree.witness (-29 / 192) true)
                  (Tree.witness (-163 / 192) true)))
              (Tree.witness (-192 / 131) false))
            (Tree.split
              (Tree.witness (-29 / 192) true)
              (Tree.witness (-96 / 19) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-5 / 32) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-17 / 96) true)
                  (Tree.witness (-96 / 61) false))
                (Tree.split
                  (Tree.witness (-3 / 16) true)
                  (Tree.witness (-167 / 192) true))))
            (Tree.witness (-17 / 96) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-7 / 8) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-161 / 192) true)
                    (Tree.split
                      (Tree.witness (-167 / 192) true)
                      (Tree.witness (-29 / 192) true)))
                  (Tree.witness (-57 / 64) true))
                (Tree.witness (-161 / 192) true))
              (Tree.witness (-29 / 32) true)))
          (Tree.split
            (Tree.witness (-83 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-31 / 192) true)
                  (Tree.witness (-167 / 192) true))
                (Tree.witness (-7 / 48) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-29 / 32) true)
                    (Tree.witness (-35 / 192) true))
                  (Tree.witness (-61 / 64) true))
                (Tree.witness (-173 / 192) true))))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 65) false)
            (Tree.split
              (Tree.witness (-31 / 192) true)
              (Tree.witness (-64 / 41) false)))
          (Tree.witness (-31 / 192) true))
        (Tree.split
          (Tree.witness (-83 / 96) true)
          (Tree.split
            (Tree.witness (-7 / 8) true)
            (Tree.split
              (Tree.witness (-29 / 192) true)
              (Tree.witness (-11 / 12) true))))))
    (Tree.split
      (Tree.split
        (Tree.witness (-32 / 7) true)
        (Tree.witness (-96 / 59) false))
      (Tree.witness (-96 / 59) false)))

private theorem cover3LLRLRLRRR : Exterior true false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) 4 cover3LLRLRLRRRTree (by decide +kernel)


private theorem cover3LLRLRLRR : Exterior true false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover3LLRLRLRRL) (hr.symm ▸ cover3LLRLRLRRR)


private theorem cover3LLRLRLR : Exterior true false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover3LLRLRLRL) (hr.symm ▸ cover3LLRLRLRR)


private theorem cover3LLRLRL : Exterior true false false (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover3LLRLRLL) (hr.symm ▸ cover3LLRLRLR)

private def cover3LLRLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-32 / 23) false)
        (Tree.witness (-77 / 96) true))
      (Tree.witness (-8 / 5) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 139) false)
              (Tree.witness (-3 / 16) true))
            (Tree.witness (-1 / 6) true))
          (Tree.split
            (Tree.witness (-192 / 133) false)
            (Tree.split
              (Tree.witness (-24 / 17) false)
              (Tree.witness (-11 / 64) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-157 / 192) true)
                (Tree.witness (-96 / 67) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-1 / 6) true)
                  (Tree.witness (-77 / 96) true))
                (Tree.split
                  (Tree.witness (-5 / 24) true)
                  (Tree.split
                    (Tree.witness (-19 / 96) true)
                    (Tree.witness (-32 / 21) false)))))
            (Tree.split
              (Tree.witness (-41 / 48) true)
              (Tree.witness (-11 / 64) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-161 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-96 / 67) false)
                      (Tree.witness (-79 / 96) true))
                    (Tree.witness (-79 / 96) true))
                  (Tree.witness (-5 / 6) true))
                (Tree.witness (-96 / 65) false)))
            (Tree.witness (-27 / 32) true))))
      (Tree.witness (-64 / 39) false)))

private theorem cover3LLRLRRLL : Exterior true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 cover3LLRLRRLLTree (by decide +kernel)

private def cover3LLRLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-7 / 48) true)
              (Tree.witness (-16 / 11) false))
            (Tree.witness (-1 / 6) true))
          (Tree.witness (-11 / 64) true))
        (Tree.split
          (Tree.witness (-64 / 45) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-29 / 192) true)
              (Tree.split
                (Tree.witness (-16 / 11) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-64 / 45) false)
                    (Tree.witness (-3 / 16) true))
                  (Tree.witness (-79 / 96) true))))
            (Tree.witness (-11 / 64) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (-5 / 6) true)
          (Tree.split
            (Tree.witness (29 / 96) false)
            (Tree.witness (-5 / 6) true)))
        (Tree.witness (-161 / 192) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (7 / 16) false)
            (Tree.witness (-64 / 41) false))
          (Tree.split
            (Tree.witness (37 / 96) false)
            (Tree.split
              (Tree.witness (-5 / 24) true)
              (Tree.witness (19 / 48) false))))
        (Tree.split
          (Tree.witness (-3 / 2) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 41) false)
              (Tree.witness (77 / 192) false))
            (Tree.witness (-64 / 41) false))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (35 / 96) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 125) false)
                (Tree.witness (-175 / 192) true))
              (Tree.witness (3 / 8) false)))
          (Tree.witness (23 / 64) false))
        (Tree.split
          (Tree.witness (-192 / 119) false)
          (Tree.split
            (Tree.witness (25 / 64) false)
            (Tree.split
              (Tree.witness (-83 / 96) true)
              (Tree.witness (5 / 12) false)))))))

private theorem cover3LLRLRRLRL : Exterior true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 cover3LLRLRRLRLTree (by decide +kernel)

private def cover3LLRLRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-11 / 64) true)
      (Tree.split
        (Tree.witness (-11 / 64) true)
        (Tree.split
          (Tree.witness (-163 / 192) true)
          (Tree.witness (-17 / 96) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 121) false)
            (Tree.witness (-1 / 4) true))
          (Tree.witness (-23 / 96) true))
        (Tree.split
          (Tree.witness (-8 / 5) false)
          (Tree.split
            (Tree.witness (-192 / 121) false)
            (Tree.witness (-1 / 4) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 29) false)
            (Tree.witness (-23 / 96) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-85 / 96) true)
              (Tree.split
                (Tree.witness (-15 / 64) true)
                (Tree.witness (-23 / 24) true)))
            (Tree.witness (-25 / 96) true)))
        (Tree.split
          (Tree.witness (-175 / 192) true)
          (Tree.split
            (Tree.witness (-64 / 39) false)
            (Tree.witness (-23 / 24) true))))))

private theorem cover3LLRLRRLRR : Exterior true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) 4 cover3LLRLRRLRRTree (by decide +kernel)


private theorem cover3LLRLRRLR : Exterior true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover3LLRLRRLRL) (hr.symm ▸ cover3LLRLRRLRR)


private theorem cover3LLRLRRL : Exterior true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover3LLRLRRLL) (hr.symm ▸ cover3LLRLRRLR)

private def cover3LLRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-192 / 133) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 43) false)
          (Tree.witness (-27 / 32) true))
        (Tree.witness (-192 / 125) false)))
    (Tree.split
      (Tree.split
        (Tree.witness (-155 / 192) true)
        (Tree.witness (-8 / 5) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-167 / 192) true)
                (Tree.split
                  (Tree.witness (-31 / 192) true)
                  (Tree.witness (-57 / 64) true)))
              (Tree.split
                (Tree.witness (-163 / 192) true)
                (Tree.witness (-37 / 192) true)))
            (Tree.witness (-43 / 48) true))
          (Tree.witness (-57 / 64) true))
        (Tree.witness (-96 / 59) false))))

private theorem cover3LLRLRRR : Exterior true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 cover3LLRLRRRTree (by decide +kernel)


private theorem cover3LLRLRR : Exterior true false false (⟨(-1 / 2), (0), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (0), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover3LLRLRRL) (hr.symm ▸ cover3LLRLRRR)


private theorem cover3LLRLR : Exterior true false false (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(-1 / 2), (0), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover3LLRLRL) (hr.symm ▸ cover3LLRLRR)

public theorem cover3LLRLR_checked : Exterior true false false (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := cover3LLRLR
private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (24 / 5) true)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (24 / 5) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (24 / 5) true)
              (Tree.split
                (Tree.witness (-192 / 73) true)
                (Tree.witness (-115 / 192) true))))
          (Tree.split
            (Tree.witness (-115 / 192) true)
            (Tree.split
              (Tree.witness (-192 / 73) true)
              (Tree.split
                (Tree.witness (-192 / 73) true)
                (Tree.split
                  (Tree.witness (24 / 5) true)
                  (Tree.witness (-60607241 / 100000000) true)))))))
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (64 / 13) true)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (64 / 13) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (24 / 5) true))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.witness (-29 / 48) true)
          (Tree.witness (15679283 / 100000000) false)))
      (Tree.split
        (Tree.witness (24 / 5) true)
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLLLLLLL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (31 / 64), (63 / 128), (17 / 32), (69 / 128), (7 / 32), (29 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (31 / 64), (63 / 128), (17 / 32), (69 / 128), (7 / 32), (29 / 128)⟩ : Box) 0 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLLLLLLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLLLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.witness (24 / 5) true)
              (Tree.split
                (Tree.witness (-192 / 73) true)
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (25000000 / 5300587) true))))
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
      (Tree.split
        (Tree.witness (24 / 5) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (24 / 5) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (24 / 5) true)
                  (Tree.split
                    (Tree.witness (-115 / 192) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (24 / 5) true))))
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (24 / 5) true)
                  (Tree.witness (-192 / 73) true))
                (Tree.witness (24 / 5) true))
              (Tree.split
                (Tree.witness (31 / 192) false)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-29 / 48) true))))
            (Tree.split
              (Tree.witness (24 / 5) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (24 / 5) true)
                    (Tree.split
                      (Tree.witness (31 / 192) false)
                      (Tree.witness (-1638027 / 6250000) true))))
                (Tree.witness (25000000 / 5300587) true))))))
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLLLLLLR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (31 / 64), (63 / 128), (17 / 32), (69 / 128), (29 / 128), (15 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (31 / 64), (63 / 128), (17 / 32), (69 / 128), (29 / 128), (15 / 64)⟩ : Box) 0 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLLLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLLLLLL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (31 / 64), (63 / 128), (17 / 32), (69 / 128), (7 / 32), (15 / 64)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (31 / 64), (63 / 128), (17 / 32), (69 / 128), (7 / 32), (15 / 64)⟩ : Box) 4 = (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (31 / 64), (63 / 128), (17 / 32), (69 / 128), (7 / 32), (29 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (31 / 64), (63 / 128), (17 / 32), (69 / 128), (7 / 32), (15 / 64)⟩ : Box) 4 = (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (31 / 64), (63 / 128), (17 / 32), (69 / 128), (29 / 128), (15 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (31 / 64), (63 / 128), (17 / 32), (69 / 128), (7 / 32), (15 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLLLLLLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLLLLLLR)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLLLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (-192 / 73) true)
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false)))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (24 / 5) true)
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false))))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLLLLLRL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (31 / 64), (63 / 128), (69 / 128), (35 / 64), (7 / 32), (29 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (31 / 64), (63 / 128), (69 / 128), (35 / 64), (7 / 32), (29 / 128)⟩ : Box) 0 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLLLLLRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLLLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (24 / 5) true)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (24 / 5) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.witness (24 / 5) true))
              (Tree.split
                (Tree.witness (-192 / 73) true)
                (Tree.split
                  (Tree.witness (24 / 5) true)
                  (Tree.witness (-192 / 73) true))))
            (Tree.split
              (Tree.witness (24 / 5) true)
              (Tree.split
                (Tree.witness (-192 / 73) true)
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 73) true)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.witness (24 / 5) true))
              (Tree.split
                (Tree.witness (-192 / 73) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-192 / 73) true)))))))
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.witness (24 / 5) true)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (25000000 / 5300587) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (24 / 5) true))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (24 / 5) true)
                  (Tree.witness (-192 / 73) true))
                (Tree.witness (24 / 5) true))
              (Tree.split
                (Tree.witness (31 / 192) false)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (24 / 5) true)
                    (Tree.witness (15679283 / 100000000) false))))))
          (Tree.witness (15679283 / 100000000) false)))
      (Tree.split
        (Tree.witness (24 / 5) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (24 / 5) true)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (24 / 5) true))))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLLLLLRR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (31 / 64), (63 / 128), (69 / 128), (35 / 64), (29 / 128), (15 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (31 / 64), (63 / 128), (69 / 128), (35 / 64), (29 / 128), (15 / 64)⟩ : Box) 0 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLLLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLLLLLR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (31 / 64), (63 / 128), (69 / 128), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (31 / 64), (63 / 128), (69 / 128), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) 4 = (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (31 / 64), (63 / 128), (69 / 128), (35 / 64), (7 / 32), (29 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (31 / 64), (63 / 128), (69 / 128), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) 4 = (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (31 / 64), (63 / 128), (69 / 128), (35 / 64), (29 / 128), (15 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (31 / 64), (63 / 128), (69 / 128), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLLLLLRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLLLLLRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLLLLL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (31 / 64), (63 / 128), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (31 / 64), (63 / 128), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) 3 = (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (31 / 64), (63 / 128), (17 / 32), (69 / 128), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (31 / 64), (63 / 128), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) 3 = (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (31 / 64), (63 / 128), (69 / 128), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (31 / 64), (63 / 128), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLLLLLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLLLLLR)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 73) true)
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 73) true)
        (Tree.split
          (Tree.witness (24 / 5) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-192 / 73) true)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (25000000 / 5300587) true)))))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 73) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (-192 / 73) true)
                  (Tree.witness (24 / 5) true))))
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 73) true)
                (Tree.witness (-29 / 48) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-50000000 / 18699419) true)))
                (Tree.split
                  (Tree.witness (-192 / 73) true)
                  (Tree.split
                    (Tree.witness (24 / 5) true)
                    (Tree.witness (-192 / 73) true))))))
          (Tree.witness (-50000000 / 18699419) true))
        (Tree.split
          (Tree.split
            (Tree.witness (24 / 5) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (24 / 5) true)))
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLLLLRL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (17 / 32), (69 / 128), (7 / 32), (15 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (17 / 32), (69 / 128), (7 / 32), (15 / 64)⟩ : Box) 4 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLLLLRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLLLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 18699419) true)
      (Tree.witness (-29 / 48) true))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLLLLRRL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (69 / 128), (35 / 64), (7 / 32), (29 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (69 / 128), (35 / 64), (7 / 32), (29 / 128)⟩ : Box) 0 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLLLLRRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLLLLRRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-50000000 / 18699419) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 73) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.witness (24 / 5) true)
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (24 / 5) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (24 / 5) true)
                (Tree.witness (-192 / 73) true)))
            (Tree.split
              (Tree.witness (-192 / 73) true)
              (Tree.split
                (Tree.witness (24 / 5) true)
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.witness (24 / 5) true)
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.witness (24 / 5) true)))))
      (Tree.witness (-192 / 73) true)))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLLLLRRRL : Exterior false true false (⟨(-3 / 16), (-47 / 256), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (69 / 128), (35 / 64), (29 / 128), (15 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-47 / 256), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (69 / 128), (35 / 64), (29 / 128), (15 / 64)⟩ : Box) 1 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLLLLRRRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLLLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 73) true)
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.witness (-192 / 73) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (24 / 5) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-192 / 73) true)))))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (-192 / 73) true)
            (Tree.witness (15679283 / 100000000) false))))
      (Tree.witness (-50000000 / 18699419) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (24 / 5) true)
                  (Tree.split
                    (Tree.witness (-29 / 48) true)
                    (Tree.witness (24 / 5) true))))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.witness (24 / 5) true)
                (Tree.witness (-115 / 192) true))
              (Tree.witness (24 / 5) true))))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (24 / 5) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-192 / 73) true))
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (24 / 5) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (25000000 / 5300587) true)))))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-60607241 / 100000000) true))))))
      (Tree.split
        (Tree.witness (-115 / 192) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLLLLRRRR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (69 / 128), (35 / 64), (29 / 128), (15 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (69 / 128), (35 / 64), (29 / 128), (15 / 64)⟩ : Box) 1 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLLLLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLLLLRRR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (69 / 128), (35 / 64), (29 / 128), (15 / 64)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (69 / 128), (35 / 64), (29 / 128), (15 / 64)⟩ : Box) 0 = (⟨(-3 / 16), (-47 / 256), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (69 / 128), (35 / 64), (29 / 128), (15 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (69 / 128), (35 / 64), (29 / 128), (15 / 64)⟩ : Box) 0 = (⟨(-47 / 256), (-23 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (69 / 128), (35 / 64), (29 / 128), (15 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (69 / 128), (35 / 64), (29 / 128), (15 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLLLLRRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLLLLRRRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLLLLRR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (69 / 128), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (69 / 128), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) 4 = (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (69 / 128), (35 / 64), (7 / 32), (29 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (69 / 128), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) 4 = (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (69 / 128), (35 / 64), (29 / 128), (15 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (69 / 128), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLLLLRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLLLLRRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLLLLR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) 3 = (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (17 / 32), (69 / 128), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) 3 = (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (69 / 128), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLLLLRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLLLLRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLLLL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) 2 = (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (31 / 64), (63 / 128), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) 2 = (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLLLLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLLLLR)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (64 / 13) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (25000000 / 5300587) true)))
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
              (Tree.witness (24 / 5) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (24 / 5) true)
                    (Tree.witness (-29 / 48) true)))))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (24 / 5) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLLLR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) 2 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLLL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) 1 = (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) 1 = (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLLLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLLLR)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (24 / 5) true)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.split
                  (Tree.witness (24 / 5) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.split
                        (Tree.witness (24 / 5) true)
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (24 / 5) true))))
                    (Tree.witness (25000000 / 5300587) true))))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (24 / 5) true))
                        (Tree.witness (15679283 / 100000000) false)))
                    (Tree.witness (24 / 5) true))
                  (Tree.witness (15679283 / 100000000) false)))))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (25000000 / 5300587) true)))))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-60607241 / 100000000) true)))))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLLRLL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (31 / 64), (63 / 128), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (31 / 64), (63 / 128), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) 3 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLLRLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLLRLRTree : Tree :=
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
                    (Tree.split
                      (Tree.split
                        (Tree.witness (24 / 5) true)
                        (Tree.split
                          (Tree.witness (-60607241 / 100000000) true)
                          (Tree.witness (24 / 5) true)))
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-29 / 48) true))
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
                            (Tree.witness (-192 / 73) true)
                            (Tree.split
                              (Tree.witness (-192 / 73) true)
                              (Tree.witness (-115 / 192) true))))
                        (Tree.witness (-192 / 73) true))
                      (Tree.witness (-50000000 / 18699419) true))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-115 / 192) true)
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (24 / 5) true)))
                      (Tree.witness (-60607241 / 100000000) true)))
                  (Tree.witness (-115 / 192) true))))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-29 / 48) true)))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-192 / 73) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-115 / 192) true)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLLRLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) 3 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLLRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) 2 = (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (31 / 64), (63 / 128), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) 2 = (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLLRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLLRLR)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.witness (24 / 5) true)
          (Tree.witness (15679283 / 100000000) false))))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLLRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) 2 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) 1 = (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) 1 = (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLLRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLLRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) 0 = (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) 0 = (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLLR)

public theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLL_checked : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) := cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRLLTree : Tree :=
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
                  (Tree.witness (-1638027 / 6250000) true)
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
              (Tree.witness (15679283 / 100000000) false)))))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRLL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.split
                    (Tree.witness (-192 / 149) false)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (-1638027 / 6250000) true))
                        (Tree.witness (15679283 / 100000000) false))
                      (Tree.witness (-50000000 / 38852541) false))))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-50000000 / 38852541) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-50000000 / 38852541) false)))
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true))))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.witness (15679283 / 100000000) false)))))))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-50000000 / 38852541) false)))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (265 / 512), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (265 / 512), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 2 = (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 2 = (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (265 / 512), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRLR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRL_checked : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRL
private def cover5LLRRRRRRRLRLLLRLLLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-50000000 / 18699419) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 35) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-50000000 / 18699419) true)
                        (Tree.split
                          (Tree.split
                            (Tree.split
                              (Tree.witness (-50000000 / 38852541) false)
                              (Tree.witness (-1638027 / 6250000) true))
                            (Tree.split
                              (Tree.witness (-50000000 / 38852541) false)
                              (Tree.witness (-1638027 / 6250000) true)))
                          (Tree.witness (-50000000 / 18699419) true)))
                      (Tree.split
                        (Tree.witness (-192 / 71) true)
                        (Tree.split
                          (Tree.split
                            (Tree.split
                              (Tree.split
                                (Tree.witness (-50000000 / 38852541) false)
                                (Tree.witness (15679283 / 100000000) false))
                              (Tree.witness (-1638027 / 6250000) true))
                            (Tree.split
                              (Tree.witness (15679283 / 100000000) false)
                              (Tree.witness (-1638027 / 6250000) true)))
                          (Tree.witness (-48 / 37) false))))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-48 / 37) false)
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-192 / 71) true))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 35) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-48 / 37) false))))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.witness (-192 / 71) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLRLL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLRLRLTree : Tree :=
  (Tree.witness (-96 / 35) true)

private theorem cover5LLRRRRRRRLRLLLRLLLRLRL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLRLRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.witness (-50000000 / 18699419) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.witness (-50000000 / 38852541) false)))
                      (Tree.witness (15679283 / 100000000) false)))
                  (Tree.witness (15679283 / 100000000) false))))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-50000000 / 38852541) false))))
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
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (29 / 192) false))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 71) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-96 / 35) true))))))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-50000000 / 18699419) true)))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-96 / 35) true))))))))

private theorem cover5LLRRRRRRRLRLLLRLLLRLRRLLLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLRLRRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLRLRRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.witness (-192 / 71) true))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (29 / 192) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true)))))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRRRLRLLLRLLLRLRRLLLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLRLRRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLRLRRLLL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) 0 = (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) 0 = (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLRLRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLRLRRLLLR)

private def cover5LLRRRRRRRLRLLLRLLLRLRRLLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLRLRRLLR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLRLRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLRLRRLL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (3 / 8)⟩ : Box) 4 = (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (3 / 8)⟩ : Box) 4 = (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (3 / 8)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLRLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLRLRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLRLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-25 / 96) true))
            (Tree.witness (15679283 / 100000000) false))))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLRLRRLR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLRLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLRLRRL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 3 = (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 3 = (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLRLRRLR)

private def cover5LLRRRRRRRLRLLLRLLLRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-5 / 8) true)
                (Tree.split
                  (Tree.witness (-192 / 71) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.split
                            (Tree.split
                              (Tree.witness (-50000000 / 18699419) true)
                              (Tree.witness (-60607241 / 100000000) true))
                            (Tree.witness (15679283 / 100000000) false)))
                        (Tree.witness (15679283 / 100000000) false))
                      (Tree.witness (-60607241 / 100000000) true)))))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (-192 / 71) true)
                  (Tree.witness (15679283 / 100000000) false))))
            (Tree.witness (-50000000 / 18699419) true))))
      (Tree.split
        (Tree.witness (-96 / 35) true)
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.witness (-53 / 192) true)
            (Tree.witness (-192 / 71) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-50000000 / 18699419) true))))
      (Tree.split
        (Tree.witness (-96 / 35) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-96 / 35) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLRLRRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (9 / 16), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (9 / 16), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLRLRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 2 = (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 2 = (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (9 / 16), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLRLR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 1 = (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 1 = (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLRL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 0 = (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 0 = (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLRRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLRR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLRR)

public theorem cover5LLRRRRRRRLRLLLRLLLR_checked : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLR
private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRRLTree : Tree :=
  (Tree.witness (192 / 43) true)

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (17 / 32), (35 / 64), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (17 / 32), (35 / 64), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192 / 43) true)
      (Tree.split
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.split
            (Tree.witness (192 / 43) true)
            (Tree.split
              (Tree.witness (-31 / 48) true)
              (Tree.witness (192 / 43) true))))
        (Tree.witness (32 / 7) true)))
    (Tree.witness (32 / 7) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRRRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (11 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (32 / 7) true)
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 43) true)
            (Tree.witness (7 / 48) false))
          (Tree.witness (32 / 7) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 49) false)
            (Tree.split
              (Tree.witness (-192 / 145) false)
              (Tree.witness (-41 / 64) true)))
          (Tree.witness (192 / 43) true))
        (Tree.split
          (Tree.witness (-96 / 73) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 145) false)
              (Tree.witness (32 / 7) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 43) true)
                  (Tree.split
                    (Tree.witness (-192 / 145) false)
                    (Tree.witness (192 / 43) true)))
                (Tree.witness (-192 / 145) false))
              (Tree.witness (192 / 43) true))))))
    (Tree.witness (192 / 43) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRRRRLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-21 / 64), (-5 / 16), (35 / 64), (9 / 16), (43 / 64), (11 / 16), (5 / 16), (21 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-21 / 64), (-5 / 16), (35 / 64), (9 / 16), (43 / 64), (11 / 16), (5 / 16), (21 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 43) true)
            (Tree.witness (-61 / 96) true))
          (Tree.witness (32 / 7) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (192 / 43) true)
            (Tree.witness (9 / 64) false))))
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
                    (Tree.witness (-41 / 64) true)
                    (Tree.witness (192 / 43) true))))
              (Tree.witness (32 / 7) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 43) true)
                  (Tree.split
                    (Tree.witness (-41 / 64) true)
                    (Tree.witness (192 / 43) true)))
                (Tree.witness (-41 / 64) true))
              (Tree.witness (-41 / 64) true))))
        (Tree.split
          (Tree.witness (-41 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (9 / 64) false)
                    (Tree.witness (192 / 43) true))
                  (Tree.witness (7 / 48) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-41 / 64) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (192 / 43) true)
                          (Tree.witness (-96 / 73) false))
                        (Tree.witness (192 / 43) true))
                      (Tree.split
                        (Tree.split
                          (Tree.witness (192 / 43) true)
                          (Tree.witness (-61 / 96) true))
                        (Tree.witness (-61 / 96) true))))
                  (Tree.split
                    (Tree.witness (-61 / 96) true)
                    (Tree.split
                      (Tree.witness (-192 / 145) false)
                      (Tree.witness (9 / 64) false)))))
              (Tree.split
                (Tree.witness (192 / 43) true)
                (Tree.split
                  (Tree.witness (-61 / 96) true)
                  (Tree.split
                    (Tree.witness (-31 / 48) true)
                    (Tree.witness (192 / 43) true)))))
            (Tree.split
              (Tree.witness (7 / 48) false)
              (Tree.witness (-61 / 96) true))))))
    (Tree.split
      (Tree.witness (32 / 7) true)
      (Tree.split
        (Tree.witness (-41 / 64) true)
        (Tree.split
          (Tree.witness (-21 / 32) true)
          (Tree.witness (192 / 43) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRRRRLR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-5 / 16), (35 / 64), (9 / 16), (43 / 64), (11 / 16), (5 / 16), (21 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-5 / 16), (35 / 64), (9 / 16), (43 / 64), (11 / 16), (5 / 16), (21 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRRRRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (35 / 64), (9 / 16), (43 / 64), (11 / 16), (5 / 16), (21 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (35 / 64), (9 / 16), (43 / 64), (11 / 16), (5 / 16), (21 / 64)⟩ : Box) 0 = (⟨(-11 / 64), (-21 / 128), (-21 / 64), (-5 / 16), (35 / 64), (9 / 16), (43 / 64), (11 / 16), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (35 / 64), (9 / 16), (43 / 64), (11 / 16), (5 / 16), (21 / 64)⟩ : Box) 0 = (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-5 / 16), (35 / 64), (9 / 16), (43 / 64), (11 / 16), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (35 / 64), (9 / 16), (43 / 64), (11 / 16), (5 / 16), (21 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRRRRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (192 / 43) true)
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 43) true)
        (Tree.split
          (Tree.witness (192 / 43) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 43) true)
                  (Tree.split
                    (Tree.witness (192 / 43) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-13 / 48) true)
                          (Tree.witness (192 / 43) true))
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-1638027 / 6250000) true)
                            (Tree.split
                              (Tree.split
                                (Tree.witness (7 / 48) false)
                                (Tree.witness (-1638027 / 6250000) true))
                              (Tree.witness (-13 / 48) true)))
                          (Tree.witness (192 / 43) true)))
                      (Tree.witness (-1638027 / 6250000) true))))
                (Tree.witness (32 / 7) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 43) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (192 / 43) true)
                        (Tree.split
                          (Tree.witness (7 / 48) false)
                          (Tree.witness (-61 / 96) true)))
                      (Tree.witness (-13 / 48) true))
                    (Tree.split
                      (Tree.witness (7 / 48) false)
                      (Tree.witness (-53 / 192) true))))
                (Tree.witness (192 / 43) true)))
            (Tree.witness (-53 / 192) true))))
      (Tree.witness (32 / 7) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRRRRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (35 / 64), (9 / 16), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (35 / 64), (9 / 16), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRRRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (35 / 64), (9 / 16), (43 / 64), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (35 / 64), (9 / 16), (43 / 64), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (35 / 64), (9 / 16), (43 / 64), (11 / 16), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (35 / 64), (9 / 16), (43 / 64), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (35 / 64), (9 / 16), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (35 / 64), (9 / 16), (43 / 64), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (35 / 64), (9 / 16), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (35 / 64), (9 / 16), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (35 / 64), (9 / 16), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (35 / 64), (9 / 16), (43 / 64), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (35 / 64), (9 / 16), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 2 = (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (17 / 32), (35 / 64), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 2 = (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (35 / 64), (9 / 16), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRRR)

public theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRR_checked : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRR
private def cover5LLRRRRRRRLRLLRRLRRLRRRLRLLTree : Tree :=
  (Tree.witness (-96 / 71) false)

private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLRLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 1 cover5LLRRRRRRRLRLLRRLRRLRRRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRLRRLRRRLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-96 / 71) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-192 / 143) false)))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.witness (-48 / 35) false)))))
      (Tree.split
        (Tree.witness (-96 / 71) false)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-64 / 47) false))))))
    (Tree.witness (-192 / 143) false))

private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLRLRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 2 cover5LLRRRRRRRLRLLRRLRRLRRRLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRLRRLRRRLRLRRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-192 / 143) false)
    (Tree.witness (-127 / 192) true))

private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLRLRRLLL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (3 / 8), (13 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (3 / 8), (13 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLRRLRRLRRRLRLRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRLRRLRRRLRLRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 71) false)
          (Tree.witness (-7 / 24) true))
        (Tree.split
          (Tree.witness (-96 / 71) false)
          (Tree.witness (-7 / 24) true)))
      (Tree.witness (-192 / 143) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 47) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 35) false)
              (Tree.witness (96 / 23) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-9 / 32) true)
                      (Tree.split
                        (Tree.witness (-7 / 24) true)
                        (Tree.witness (64 / 15) true)))
                    (Tree.witness (-19 / 64) true))
                  (Tree.witness (-9 / 32) true))
                (Tree.witness (-64 / 47) false))
              (Tree.split
                (Tree.witness (64 / 15) true)
                (Tree.witness (-48 / 35) false)))))
        (Tree.split
          (Tree.witness (-64 / 47) false)
          (Tree.split
            (Tree.witness (-64 / 47) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-55 / 192) true)
                (Tree.witness (-64 / 47) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 23) true)
                  (Tree.split
                    (Tree.witness (-48 / 35) false)
                    (Tree.witness (-55 / 192) true)))
                (Tree.witness (-64 / 47) false))))))
      (Tree.witness (-96 / 71) false)))

private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLRLRRLLRL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) 1 cover5LLRRRRRRRLRLLRRLRRLRRRLRLRRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRLRRLRRRLRLRRLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 71) false)
                  (Tree.witness (-7 / 24) true))
                (Tree.witness (-9 / 32) true))
              (Tree.witness (-96 / 71) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-43 / 64) true)
                  (Tree.split
                    (Tree.witness (-64 / 47) false)
                    (Tree.split
                      (Tree.witness (-55 / 192) true)
                      (Tree.witness (-2 / 3) true))))
                (Tree.split
                  (Tree.witness (-2 / 3) true)
                  (Tree.split
                    (Tree.witness (-9 / 32) true)
                    (Tree.witness (25 / 192) false))))
              (Tree.witness (-21 / 32) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 8) false)
              (Tree.witness (-2 / 3) true))
            (Tree.witness (-2 / 3) true)))
        (Tree.split
          (Tree.witness (-55 / 192) true)
          (Tree.split
            (Tree.witness (-19 / 64) true)
            (Tree.split
              (Tree.witness (-7 / 24) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-2 / 3) true)
                  (Tree.witness (-19 / 64) true))
                (Tree.witness (-9 / 32) true))))))
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 35) false)
          (Tree.witness (23 / 192) false))
        (Tree.witness (-55 / 192) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-96 / 71) false)
        (Tree.split
          (Tree.witness (-96 / 71) false)
          (Tree.split
            (Tree.witness (-9 / 32) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-21 / 32) true)
                (Tree.split
                  (Tree.witness (-65 / 96) true)
                  (Tree.witness (-7 / 24) true)))
              (Tree.witness (-43 / 64) true)))))
      (Tree.witness (-48 / 35) false)))

private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLRLRRLLRRL : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-17 / 64), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-17 / 64), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) 2 cover5LLRRRRRRRLRLLRRLRRLRRRLRLRRLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRLRRLRRRLRLRRLLRRRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-127 / 192) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-55 / 192) true)
                  (Tree.witness (96 / 23) true))
                (Tree.split
                  (Tree.witness (-55 / 192) true)
                  (Tree.witness (-2 / 3) true)))
              (Tree.witness (-7 / 24) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-55 / 192) true)
                  (Tree.split
                    (Tree.witness (-9 / 32) true)
                    (Tree.witness (-48 / 35) false)))
                (Tree.split
                  (Tree.witness (-55 / 192) true)
                  (Tree.witness (-127 / 192) true)))
              (Tree.witness (-7 / 24) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-127 / 192) true)
              (Tree.witness (-55 / 192) true))
            (Tree.split
              (Tree.witness (-64 / 47) false)
              (Tree.witness (-55 / 192) true))))
        (Tree.split
          (Tree.witness (96 / 23) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-65 / 96) true)
              (Tree.witness (96 / 23) true))
            (Tree.split
              (Tree.witness (-65 / 96) true)
              (Tree.split
                (Tree.witness (96 / 23) true)
                (Tree.witness (-2 / 3) true))))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-2 / 3) true)
              (Tree.witness (-7 / 24) true))
            (Tree.split
              (Tree.witness (-127 / 192) true)
              (Tree.witness (-7 / 24) true)))
          (Tree.split
            (Tree.witness (-127 / 192) true)
            (Tree.split
              (Tree.witness (-65 / 96) true)
              (Tree.split
                (Tree.witness (-55 / 192) true)
                (Tree.witness (-43 / 64) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (-2 / 3) true)
            (Tree.split
              (Tree.witness (-131 / 192) true)
              (Tree.witness (96 / 23) true)))
          (Tree.witness (-65 / 96) true)))))

private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLRLRRLLRRRLL : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-17 / 64), (-1 / 4), (5 / 8), (41 / 64), (13 / 16), (53 / 64), (13 / 32), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-9 / 64), (-1 / 8), (-17 / 64), (-1 / 4), (5 / 8), (41 / 64), (13 / 16), (53 / 64), (13 / 32), (7 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLRRLRRLRRRLRLRRLLRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRLRRLRRRLRLRRLLRRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-131 / 192) true)
            (Tree.split
              (Tree.witness (-64 / 47) false)
              (Tree.witness (-43 / 64) true)))
          (Tree.witness (1 / 8) false))
        (Tree.witness (-65 / 96) true))
      (Tree.witness (-65 / 96) true))
    (Tree.witness (-65 / 96) true))

private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLRLRRLLRRRLRL : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-17 / 64), (-1 / 4), (5 / 8), (41 / 64), (53 / 64), (27 / 32), (13 / 32), (27 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-9 / 64), (-1 / 8), (-17 / 64), (-1 / 4), (5 / 8), (41 / 64), (53 / 64), (27 / 32), (13 / 32), (27 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLRRLRRLRRRLRLRRLLRRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRLRRLRRRLRLRRLLRRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.split
                (Tree.witness (-55 / 192) true)
                (Tree.split
                  (Tree.witness (-9 / 32) true)
                  (Tree.witness (-2 / 3) true))))
            (Tree.witness (-7 / 24) true))
          (Tree.witness (-9 / 32) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 47) false)
            (Tree.witness (-7 / 24) true))
          (Tree.split
            (Tree.witness (-64 / 47) false)
            (Tree.witness (-7 / 24) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 23) true)
                  (Tree.witness (-2 / 3) true))
                (Tree.witness (-2 / 3) true))
              (Tree.witness (-43 / 64) true))
            (Tree.witness (96 / 23) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.witness (-64 / 47) false))
                (Tree.split
                  (Tree.witness (96 / 23) true)
                  (Tree.witness (-43 / 64) true)))
              (Tree.witness (-2 / 3) true))
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.split
                (Tree.witness (-7 / 24) true)
                (Tree.witness (96 / 23) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (-65 / 96) true)
            (Tree.split
              (Tree.witness (-48 / 35) false)
              (Tree.witness (-127 / 192) true)))
          (Tree.split
            (Tree.witness (-43 / 64) true)
            (Tree.split
              (Tree.witness (-48 / 35) false)
              (Tree.split
                (Tree.witness (-9 / 32) true)
                (Tree.witness (-43 / 64) true)))))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (1 / 8) false)
            (Tree.witness (-7 / 24) true))
          (Tree.witness (1 / 8) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-65 / 96) true)
            (Tree.witness (-55 / 192) true))
          (Tree.split
            (Tree.witness (-65 / 96) true)
            (Tree.witness (-55 / 192) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-65 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-55 / 192) true)
                (Tree.witness (-2 / 3) true))
              (Tree.witness (-43 / 64) true)))
          (Tree.split
            (Tree.witness (-65 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-55 / 192) true)
                (Tree.witness (-127 / 192) true))
              (Tree.witness (-2 / 3) true))))
        (Tree.witness (-43 / 64) true))))

private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLRLRRLLRRRLRR : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-17 / 64), (-1 / 4), (5 / 8), (41 / 64), (53 / 64), (27 / 32), (27 / 64), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-9 / 64), (-1 / 8), (-17 / 64), (-1 / 4), (5 / 8), (41 / 64), (53 / 64), (27 / 32), (27 / 64), (7 / 16)⟩ : Box) 0 cover5LLRRRRRRRLRLLRRLRRLRRRLRLRRLLRRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLRLRRLLRRRLR : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-17 / 64), (-1 / 4), (5 / 8), (41 / 64), (53 / 64), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-9 / 64), (-1 / 8), (-17 / 64), (-1 / 4), (5 / 8), (41 / 64), (53 / 64), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) 4 = (⟨(-9 / 64), (-1 / 8), (-17 / 64), (-1 / 4), (5 / 8), (41 / 64), (53 / 64), (27 / 32), (13 / 32), (27 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-9 / 64), (-1 / 8), (-17 / 64), (-1 / 4), (5 / 8), (41 / 64), (53 / 64), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) 4 = (⟨(-9 / 64), (-1 / 8), (-17 / 64), (-1 / 4), (5 / 8), (41 / 64), (53 / 64), (27 / 32), (27 / 64), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-9 / 64), (-1 / 8), (-17 / 64), (-1 / 4), (5 / 8), (41 / 64), (53 / 64), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLRLRRLLRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLRLRRLLRRRLRR)


private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLRLRRLLRRRL : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-17 / 64), (-1 / 4), (5 / 8), (41 / 64), (13 / 16), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-9 / 64), (-1 / 8), (-17 / 64), (-1 / 4), (5 / 8), (41 / 64), (13 / 16), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) 3 = (⟨(-9 / 64), (-1 / 8), (-17 / 64), (-1 / 4), (5 / 8), (41 / 64), (13 / 16), (53 / 64), (13 / 32), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-9 / 64), (-1 / 8), (-17 / 64), (-1 / 4), (5 / 8), (41 / 64), (13 / 16), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) 3 = (⟨(-9 / 64), (-1 / 8), (-17 / 64), (-1 / 4), (5 / 8), (41 / 64), (53 / 64), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-9 / 64), (-1 / 8), (-17 / 64), (-1 / 4), (5 / 8), (41 / 64), (13 / 16), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLRLRRLLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLRLRRLLRRRLR)

private def cover5LLRRRRRRRLRLLRRLRRLRRRLRLRRLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-11 / 16) true)
      (Tree.split
        (Tree.witness (-64 / 47) false)
        (Tree.witness (-65 / 96) true)))
    (Tree.split
      (Tree.witness (-131 / 192) true)
      (Tree.split
        (Tree.witness (-64 / 47) false)
        (Tree.witness (-43 / 64) true))))

private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLRLRRLLRRRR : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-17 / 64), (-1 / 4), (41 / 64), (21 / 32), (13 / 16), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-9 / 64), (-1 / 8), (-17 / 64), (-1 / 4), (41 / 64), (21 / 32), (13 / 16), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLRRLRRLRRRLRLRRLLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLRLRRLLRRR : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-17 / 64), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-9 / 64), (-1 / 8), (-17 / 64), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) 2 = (⟨(-9 / 64), (-1 / 8), (-17 / 64), (-1 / 4), (5 / 8), (41 / 64), (13 / 16), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-9 / 64), (-1 / 8), (-17 / 64), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) 2 = (⟨(-9 / 64), (-1 / 8), (-17 / 64), (-1 / 4), (41 / 64), (21 / 32), (13 / 16), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-9 / 64), (-1 / 8), (-17 / 64), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLRLRRLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLRLRRLLRRRR)


private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLRLRRLLRR : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) 1 = (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-17 / 64), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) 1 = (⟨(-9 / 64), (-1 / 8), (-17 / 64), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLRLRRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLRLRRLLRRR)


private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLRLRRLLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) 0 = (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) 0 = (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLRLRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLRLRRLLRR)


private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLRLRRLL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (3 / 8), (7 / 16)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (3 / 8), (7 / 16)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (3 / 8), (7 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLRLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLRLRRLLR)

private def cover5LLRRRRRRRLRLLRRLRRLRRRLRLRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-64 / 47) false)
    (Tree.split
      (Tree.split
        (Tree.witness (-48 / 35) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 71) false)
              (Tree.split
                (Tree.witness (-64 / 47) false)
                (Tree.split
                  (Tree.witness (-9 / 32) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-64 / 47) false)
                        (Tree.witness (-55 / 192) true))
                      (Tree.split
                        (Tree.witness (-64 / 47) false)
                        (Tree.witness (-55 / 192) true)))
                    (Tree.witness (-64 / 47) false)))))
            (Tree.witness (-192 / 139) false))
          (Tree.witness (-96 / 71) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (23 / 192) false)
              (Tree.witness (-7 / 24) true))
            (Tree.witness (1 / 8) false))
          (Tree.witness (-64 / 47) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 8) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-55 / 192) true)
                    (Tree.witness (-48 / 35) false))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (25 / 192) false)
                        (Tree.witness (-9 / 32) true))
                      (Tree.split
                        (Tree.witness (1 / 8) false)
                        (Tree.witness (-55 / 192) true)))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-43 / 64) true)
                        (Tree.split
                          (Tree.witness (-48 / 35) false)
                          (Tree.split
                            (Tree.witness (-55 / 192) true)
                            (Tree.witness (-2 / 3) true))))
                      (Tree.witness (-192 / 139) false))))
                (Tree.witness (25 / 192) false)))
            (Tree.witness (25 / 192) false))
          (Tree.witness (-192 / 139) false)))))

private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLRLRRLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (27 / 32), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (27 / 32), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLRRLRRLRRRLRLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLRLRRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 3 = (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 3 = (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (27 / 32), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLRLRRLR)

private def cover5LLRRRRRRRLRLLRRLRRLRRRLRLRRRTree : Tree :=
  (Tree.witness (-96 / 71) false)

private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLRLRRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (21 / 32), (11 / 16), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (21 / 32), (11 / 16), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLRRLRRLRRRLRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLRLRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 2 = (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 2 = (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (21 / 32), (11 / 16), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLRLRRR)


private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLRLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 1 = (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 1 = (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLRLRR)


private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLRL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 0 = (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 0 = (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLRLR)

private def cover5LLRRRRRRRLRLLRRLRRLRRRLRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-55 / 192) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-19 / 64) true)
                (Tree.witness (-64 / 47) false))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (-55 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 143) false)
          (Tree.witness (-5 / 16) true))
        (Tree.witness (-48 / 35) false))))

private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLRRL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 1 cover5LLRRRRRRRLRLLRRLRRLRRRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRLRRLRRRLRRRLTree : Tree :=
  (Tree.witness (-59 / 192) true)

private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLRRRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 2 cover5LLRRRRRRRLRLLRRLRRLRRRLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRLRRLRRRLRRRRLLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-29 / 96) true)
    (Tree.split
      (Tree.witness (-7 / 24) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 47) false)
            (Tree.split
              (Tree.witness (-7 / 24) true)
              (Tree.split
                (Tree.witness (96 / 23) true)
                (Tree.witness (-96 / 71) false))))
          (Tree.witness (-59 / 192) true))
        (Tree.split
          (Tree.witness (-48 / 35) false)
          (Tree.witness (-59 / 192) true)))))

private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLRRRRLLLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (7 / 16), (15 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (7 / 16), (15 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLRRLRRLRRRLRRRRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRLRRLRRRLRRRRLLLRLTree : Tree :=
  (Tree.witness (-29 / 96) true)

private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLRRRRLLLRL : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-17 / 64), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (7 / 16), (15 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-17 / 64), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (7 / 16), (15 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLRRLRRLRRRLRRRRLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRLRRLRRRLRRRRLLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-29 / 96) true)
          (Tree.witness (96 / 23) true))
        (Tree.split
          (Tree.witness (-19 / 64) true)
          (Tree.split
            (Tree.witness (-55 / 192) true)
            (Tree.split
              (Tree.witness (96 / 23) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 23) true)
                  (Tree.witness (-2 / 3) true))
                (Tree.witness (-19 / 64) true))))))
      (Tree.witness (-59 / 192) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-55 / 192) true)
        (Tree.split
          (Tree.witness (-19 / 64) true)
          (Tree.split
            (Tree.witness (-7 / 24) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-55 / 192) true)
                  (Tree.witness (-127 / 192) true))
                (Tree.witness (-19 / 64) true))
              (Tree.witness (-55 / 192) true)))))
      (Tree.witness (-59 / 192) true)))

private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLRRRRLLLRRL : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-17 / 64), (-1 / 4), (5 / 8), (41 / 64), (13 / 16), (27 / 32), (7 / 16), (15 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-9 / 64), (-1 / 8), (-17 / 64), (-1 / 4), (5 / 8), (41 / 64), (13 / 16), (27 / 32), (7 / 16), (15 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLRRLRRLRRRLRRRRLLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRLRRLRRRLRRRRLLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-55 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 23) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-48 / 35) false)
                  (Tree.witness (-127 / 192) true))
                (Tree.witness (-19 / 64) true)))
            (Tree.witness (-48 / 35) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (-7 / 24) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-43 / 64) true)
                (Tree.witness (-29 / 96) true))
              (Tree.split
                (Tree.witness (-43 / 64) true)
                (Tree.witness (-29 / 96) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-65 / 96) true)
                (Tree.witness (-7 / 24) true))
              (Tree.split
                (Tree.witness (-43 / 64) true)
                (Tree.witness (-7 / 24) true)))
            (Tree.witness (-2 / 3) true))))
      (Tree.witness (-29 / 96) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-7 / 24) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 139) false)
                (Tree.witness (-19 / 64) true))
              (Tree.split
                (Tree.witness (-48 / 35) false)
                (Tree.witness (-19 / 64) true)))
            (Tree.witness (-48 / 35) false)))
        (Tree.split
          (Tree.witness (-55 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-43 / 64) true)
                (Tree.witness (-19 / 64) true))
              (Tree.split
                (Tree.witness (-2 / 3) true)
                (Tree.witness (-19 / 64) true)))
            (Tree.split
              (Tree.witness (-2 / 3) true)
              (Tree.split
                (Tree.witness (-131 / 192) true)
                (Tree.witness (-55 / 192) true))))))
      (Tree.witness (-29 / 96) true)))

private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLRRRRLLLRRR : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-17 / 64), (-1 / 4), (41 / 64), (21 / 32), (13 / 16), (27 / 32), (7 / 16), (15 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-9 / 64), (-1 / 8), (-17 / 64), (-1 / 4), (41 / 64), (21 / 32), (13 / 16), (27 / 32), (7 / 16), (15 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLRRLRRLRRRLRRRRLLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLRRRRLLLRR : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-17 / 64), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (7 / 16), (15 / 32)⟩ : Box) := by
  have hl : left (⟨(-9 / 64), (-1 / 8), (-17 / 64), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (7 / 16), (15 / 32)⟩ : Box) 2 = (⟨(-9 / 64), (-1 / 8), (-17 / 64), (-1 / 4), (5 / 8), (41 / 64), (13 / 16), (27 / 32), (7 / 16), (15 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-9 / 64), (-1 / 8), (-17 / 64), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (7 / 16), (15 / 32)⟩ : Box) 2 = (⟨(-9 / 64), (-1 / 8), (-17 / 64), (-1 / 4), (41 / 64), (21 / 32), (13 / 16), (27 / 32), (7 / 16), (15 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-9 / 64), (-1 / 8), (-17 / 64), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (7 / 16), (15 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLRRRRLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLRRRRLLLRRR)


private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLRRRRLLLR : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (7 / 16), (15 / 32)⟩ : Box) := by
  have hl : left (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (7 / 16), (15 / 32)⟩ : Box) 1 = (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-17 / 64), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (7 / 16), (15 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (7 / 16), (15 / 32)⟩ : Box) 1 = (⟨(-9 / 64), (-1 / 8), (-17 / 64), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (7 / 16), (15 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (7 / 16), (15 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLRRRRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLRRRRLLLRR)


private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLRRRRLLL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (7 / 16), (15 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (7 / 16), (15 / 32)⟩ : Box) 0 = (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (7 / 16), (15 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (7 / 16), (15 / 32)⟩ : Box) 0 = (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (7 / 16), (15 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (7 / 16), (15 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLRRRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLRRRRLLLR)

private def cover5LLRRRRRRRLRLLRRLRRLRRRLRRRRLLRTree : Tree :=
  (Tree.witness (-61 / 192) true)

private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLRRRRLLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (15 / 32), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (15 / 32), (1 / 2)⟩ : Box) 0 cover5LLRRRRRRRLRLLRRLRRLRRRLRRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLRRRRLL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (7 / 16), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (7 / 16), (1 / 2)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (7 / 16), (15 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (7 / 16), (1 / 2)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (15 / 32), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (7 / 16), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLRRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLRRRRLLR)

private def cover5LLRRRRRRRLRLLRRLRRLRRRLRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-7 / 24) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 47) false)
              (Tree.witness (-59 / 192) true))
            (Tree.witness (-55 / 192) true))))
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-55 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-7 / 24) true)
                  (Tree.split
                    (Tree.witness (-9 / 32) true)
                    (Tree.witness (-64 / 47) false)))
                (Tree.split
                  (Tree.witness (-7 / 24) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-7 / 24) true)
                            (Tree.witness (-65 / 96) true))
                          (Tree.witness (-65 / 96) true))
                        (Tree.witness (-19 / 64) true))
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-55 / 192) true)
                          (Tree.witness (-43 / 64) true))
                        (Tree.witness (-19 / 64) true)))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-131 / 192) true)
                        (Tree.witness (-7 / 24) true))
                      (Tree.witness (-192 / 139) false)))))
              (Tree.witness (-29 / 96) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 139) false)
                (Tree.split
                  (Tree.witness (-7 / 24) true)
                  (Tree.split
                    (Tree.witness (-55 / 192) true)
                    (Tree.witness (-192 / 139) false))))
              (Tree.witness (-29 / 96) true))))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLRRRRLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (27 / 32), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (27 / 32), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 4 cover5LLRRRRRRRLRLLRRLRRLRRRLRRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLRRRRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 3 = (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 3 = (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (27 / 32), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLRRRRLR)

private def cover5LLRRRRRRRLRLLRRLRRLRRRLRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-64 / 47) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 47) false)
                (Tree.witness (-5 / 16) true))
              (Tree.witness (-7 / 24) true))
            (Tree.witness (-96 / 71) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 35) false)
                (Tree.split
                  (Tree.witness (-7 / 24) true)
                  (Tree.split
                    (Tree.witness (-59 / 192) true)
                    (Tree.split
                      (Tree.witness (-19 / 64) true)
                      (Tree.split
                        (Tree.witness (-127 / 192) true)
                        (Tree.witness (-48 / 35) false))))))
              (Tree.split
                (Tree.witness (-64 / 47) false)
                (Tree.split
                  (Tree.witness (-19 / 64) true)
                  (Tree.split
                    (Tree.witness (-59 / 192) true)
                    (Tree.split
                      (Tree.witness (-19 / 64) true)
                      (Tree.witness (-48 / 35) false))))))
            (Tree.witness (-64 / 47) false))))
      (Tree.witness (-5 / 16) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-64 / 47) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-7 / 24) true)
            (Tree.witness (-96 / 71) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 47) false)
                (Tree.witness (-7 / 24) true))
              (Tree.split
                (Tree.witness (-64 / 47) false)
                (Tree.witness (-19 / 64) true)))
            (Tree.witness (-96 / 71) false))))
      (Tree.witness (-59 / 192) true)))

private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLRRRRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (21 / 32), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (21 / 32), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 3 cover5LLRRRRRRRLRLLRRLRRLRRRLRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLRRRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 2 = (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 2 = (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (21 / 32), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLRRRRR)


private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLRRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 1 = (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 1 = (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLRRRR)


private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 0 = (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 0 = (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLRRR)


private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 4 = (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 4 = (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLRR)

public theorem cover5LLRRRRRRRLRLLRRLRRLRRRLR_checked : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := cover5LLRRRRRRRLRLLRRLRRLRRRLR

end CFM.Six.PhaseCover
