module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover3LLLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (23 / 24) false)
        (Tree.split
          (Tree.split
            (Tree.witness (31 / 32) false)
            (Tree.witness (-64 / 57) false))
          (Tree.split
            (Tree.witness (23 / 24) false)
            (Tree.witness (-64 / 57) false))))
      (Tree.witness (-64 / 55) false))
    (Tree.split
      (Tree.witness (57 / 64) false)
      (Tree.split
        (Tree.witness (29 / 32) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (41 / 48) false)
                (Tree.witness (-1 / 6) true))
              (Tree.witness (-9 / 64) true))
            (Tree.witness (163 / 192) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (55 / 64) false)
                (Tree.witness (-96 / 77) false))
              (Tree.witness (157 / 192) false))
            (Tree.witness (83 / 96) false))))))

private theorem cover3LLLLLLLL : Exterior true false false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true false false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 cover3LLLLLLLLTree (by decide +kernel)

private def cover3LLLLLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-24 / 7) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 53) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (-4) true)))
        (Tree.split
          (Tree.witness (-96 / 83) false)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 25) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-50000000 / 38852541) false)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.split
                (Tree.witness (61 / 64) false)
                (Tree.witness (-19 / 32) true))
              (Tree.witness (-50000000 / 38852541) false)))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (185 / 192) false))
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.split
                        (Tree.witness (-48 / 11) true)
                        (Tree.split
                          (Tree.witness (-96 / 25) true)
                          (Tree.witness (-121 / 192) true)))))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (-5 / 96) true))
                  (Tree.witness (-50000000 / 38852541) false))
                (Tree.witness (-60607241 / 100000000) true)))))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.witness (-50000000 / 38852541) false))

private theorem cover3LLLLLLLRL : Exterior true false false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) :=
  check_sound true false false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 cover3LLLLLLLRLTree (by decide +kernel)

private def cover3LLLLLLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (85 / 96) false)
      (Tree.witness (-192 / 41) true))
    (Tree.split
      (Tree.witness (85 / 96) false)
      (Tree.witness (-192 / 41) true)))

private theorem cover3LLLLLLLRRLL : Exterior true false false (⟨(-1), (-3 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(-1), (-3 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 1 cover3LLLLLLLRRLLTree (by decide +kernel)

private def cover3LLLLLLLRRLRLTree : Tree :=
  (Tree.split
    (Tree.witness (57 / 64) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 15) true)
          (Tree.split
            (Tree.split
              (Tree.witness (59 / 64) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-32 / 7) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-60607241 / 100000000) true)
                          (Tree.witness (59 / 64) false))
                        (Tree.witness (53 / 192) false))
                      (Tree.witness (-60607241 / 100000000) true)))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (89 / 96) false)
                        (Tree.witness (-7 / 96) true))
                      (Tree.split
                        (Tree.witness (89 / 96) false)
                        (Tree.split
                          (Tree.witness (-60607241 / 100000000) true)
                          (Tree.witness (181 / 192) false))))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-119 / 192) true)
                        (Tree.witness (-1 / 16) true))
                      (Tree.witness (-60607241 / 100000000) true))))
                (Tree.witness (15 / 16) false)))
            (Tree.split
              (Tree.witness (89 / 96) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 43) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (15 / 16) false)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (7 / 8) false)
              (Tree.witness (-48 / 11) true))
            (Tree.witness (-64 / 15) true))
          (Tree.split
            (Tree.split
              (Tree.witness (57 / 64) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-7 / 96) true)
                      (Tree.split
                        (Tree.witness (-5 / 8) true)
                        (Tree.witness (-5 / 64) true)))
                    (Tree.witness (-31 / 48) true))
                  (Tree.split
                    (Tree.witness (-5 / 64) true)
                    (Tree.witness (-127 / 192) true)))
                (Tree.witness (85 / 96) false)))
            (Tree.split
              (Tree.witness (43 / 48) false)
              (Tree.split
                (Tree.witness (-21 / 32) true)
                (Tree.witness (43 / 48) false))))))
      (Tree.witness (169 / 192) false)))

private theorem cover3LLLLLLLRRLRL : Exterior true false false (⟨(-3 / 4), (-1 / 2), (-1), (-3 / 4), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(-3 / 4), (-1 / 2), (-1), (-3 / 4), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 2 cover3LLLLLLLRRLRLTree (by decide +kernel)

private def cover3LLLLLLLRRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (57 / 64) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 11) true)
            (Tree.witness (185 / 192) false))
          (Tree.split
            (Tree.split
              (Tree.witness (89 / 96) false)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (15 / 16) false)))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (169 / 192) false)
              (Tree.witness (-48 / 11) true))
            (Tree.split
              (Tree.witness (169 / 192) false)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (169 / 192) false))))
          (Tree.split
            (Tree.split
              (Tree.witness (43 / 48) false)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (43 / 48) false)))
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.witness (85 / 96) false)))

private theorem cover3LLLLLLLRRLRR : Exterior true false false (⟨(-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 2 cover3LLLLLLLRRLRRTree (by decide +kernel)


private theorem cover3LLLLLLLRRLR : Exterior true false false (⟨(-3 / 4), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-3 / 4), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(-3 / 4), (-1 / 2), (-1), (-3 / 4), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 4), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-3 / 4), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 1 (hl.symm ▸ cover3LLLLLLLRRLRL) (hr.symm ▸ cover3LLLLLLLRRLRR)


private theorem cover3LLLLLLLRRL : Exterior true false false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(-1), (-3 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(-3 / 4), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 (hl.symm ▸ cover3LLLLLLLRRLL) (hr.symm ▸ cover3LLLLLLLRRLR)

private def cover3LLLLLLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 61) true)
          (Tree.witness (19 / 24) false))
        (Tree.witness (-48 / 11) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (51 / 64) false))
        (Tree.witness (-192 / 41) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-16 / 13) false)
          (Tree.witness (151 / 192) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 47) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (163 / 192) false)
                  (Tree.witness (-3 / 32) true))
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (41 / 48) false)))))
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.witness (77 / 96) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (19 / 24) false))
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (13 / 16) false)))))

private theorem cover3LLLLLLLRRR : Exterior true false false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 cover3LLLLLLLRRRTree (by decide +kernel)


private theorem cover3LLLLLLLRR : Exterior true false false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover3LLLLLLLRRL) (hr.symm ▸ cover3LLLLLLLRRR)


private theorem cover3LLLLLLLR : Exterior true false false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover3LLLLLLLRL) (hr.symm ▸ cover3LLLLLLLRR)


private theorem cover3LLLLLLL : Exterior true false false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover3LLLLLLLL) (hr.symm ▸ cover3LLLLLLLR)

private def cover3LLLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (91 / 96) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (175 / 192) false))
              (Tree.witness (-50000000 / 38852541) false)))
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (181 / 192) false))
              (Tree.witness (-50000000 / 38852541) false)))))
      (Tree.witness (57 / 64) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (-50000000 / 38852541) false))
      (Tree.split
        (Tree.split
          (Tree.witness (179 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (85 / 96) false)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (7 / 8) false)))
            (Tree.witness (29 / 32) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (51 / 64) false))
              (Tree.split
                (Tree.witness (-64 / 49) false)
                (Tree.witness (157 / 192) false)))
            (Tree.split
              (Tree.witness (53 / 64) false)
              (Tree.split
                (Tree.witness (-139 / 192) true)
                (Tree.witness (155 / 192) false))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (19 / 24) false))
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (13 / 16) false)))
            (Tree.split
              (Tree.witness (79 / 96) false)
              (Tree.split
                (Tree.witness (-3 / 4) true)
                (Tree.witness (77 / 96) false))))))))

private theorem cover3LLLLLLR : Exterior true false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 cover3LLLLLLRTree (by decide +kernel)


private theorem cover3LLLLLL : Exterior true false false (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover3LLLLLLL) (hr.symm ▸ cover3LLLLLLR)

private def cover3LLLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (47 / 192) false)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-55 / 96) true)
                (Tree.split
                  (Tree.witness (11 / 12) false)
                  (Tree.witness (-60607241 / 100000000) true)))))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (11 / 48) false))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 169) false)
                  (Tree.witness (3 / 16) false))
                (Tree.witness (-50000000 / 38852541) false)))
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.witness (-32 / 27) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.witness (11 / 64) false))
            (Tree.split
              (Tree.witness (-11 / 16) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-11 / 16) true)))))
          (Tree.split
            (Tree.split
              (Tree.witness (-131 / 192) true)
              (Tree.witness (31 / 192) false))
            (Tree.witness (-45 / 64) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (11 / 12) false)
        (Tree.witness (19 / 96) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (35 / 192) false)
                (Tree.witness (-5 / 32) true))
              (Tree.witness (31 / 192) false))
            (Tree.split
              (Tree.split
                (Tree.witness (83 / 96) false)
                (Tree.split
                  (Tree.witness (-64 / 51) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-29 / 192) true)
                      (Tree.split
                        (Tree.witness (-50000000 / 38852541) false)
                        (Tree.witness (-31 / 192) true)))
                    (Tree.split
                      (Tree.witness (11 / 64) false)
                      (Tree.witness (-50000000 / 38852541) false)))))
              (Tree.witness (13 / 16) false)))
          (Tree.split
            (Tree.witness (11 / 64) false)
            (Tree.split
              (Tree.split
                (Tree.witness (167 / 192) false)
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.witness (157 / 192) false))))
        (Tree.witness (17 / 96) false))))

private theorem cover3LLLLLRLL : Exterior true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 cover3LLLLLRLLTree (by decide +kernel)

private def cover3LLLLLRLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-60607241 / 100000000) true)
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.witness (-137 / 192) true)))

private theorem cover3LLLLLRLRL : Exterior true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 cover3LLLLLRLRLTree (by decide +kernel)

private def cover3LLLLLRLRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (175 / 192) false)
        (Tree.witness (15 / 64) false))
      (Tree.split
        (Tree.witness (169 / 192) false)
        (Tree.witness (11 / 48) false)))
    (Tree.witness (83 / 96) false))

private theorem cover3LLLLLRLRRLLLL : Exterior true false false (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 3 cover3LLLLLRLRRLLLLTree (by decide +kernel)

private def cover3LLLLLRLRRLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (173 / 192) false))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (29 / 32) false)
                    (Tree.split
                      (Tree.witness (25 / 96) false)
                      (Tree.witness (175 / 192) false)))
                  (Tree.split
                    (Tree.witness (175 / 192) false)
                    (Tree.witness (-192 / 35) true)))
                (Tree.witness (49 / 192) false))
              (Tree.split
                (Tree.witness (61 / 64) false)
                (Tree.witness (1 / 4) false)))))
        (Tree.split
          (Tree.witness (-29 / 48) true)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 17) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (43 / 48) false)))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))))))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (55 / 64) false))
          (Tree.split
            (Tree.witness (-2 / 3) true)
            (Tree.split
              (Tree.split
                (Tree.witness (29 / 32) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-121 / 192) true)
                    (Tree.witness (49 / 192) false))
                  (Tree.witness (-21 / 32) true)))
              (Tree.split
                (Tree.witness (169 / 192) false)
                (Tree.witness (-125 / 192) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (167 / 192) false))
          (Tree.witness (-31 / 48) true)))
      (Tree.witness (-125 / 192) true)))

private theorem cover3LLLLLRLRRLLLRL : Exterior true false false (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4), (-1), (-1 / 2)⟩ : Box) 4 cover3LLLLLRLRRLLLRLTree (by decide +kernel)

private def cover3LLLLLRLRRLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (29 / 32) false)
      (Tree.split
        (Tree.split
          (Tree.witness (85 / 96) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (25 / 96) false)
                  (Tree.split
                    (Tree.witness (57 / 64) false)
                    (Tree.witness (1 / 4) false)))
                (Tree.witness (15 / 64) false))
              (Tree.split
                (Tree.witness (173 / 192) false)
                (Tree.witness (11 / 48) false)))
            (Tree.witness (25000000 / 5300587) false)))
        (Tree.split
          (Tree.witness (57 / 64) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (57 / 64) false)
                    (Tree.witness (49 / 192) false))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.split
                (Tree.witness (29 / 32) false)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (43 / 48) false)))))
    (Tree.split
      (Tree.witness (55 / 64) false)
      (Tree.split
        (Tree.split
          (Tree.witness (27 / 32) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (167 / 192) false)
                (Tree.witness (43 / 192) false))
              (Tree.witness (167 / 192) false))
            (Tree.witness (53 / 64) false)))
        (Tree.split
          (Tree.witness (163 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (169 / 192) false)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-125 / 192) true))
            (Tree.witness (161 / 192) false))))))

private theorem cover3LLLLLRLRRLLLRR : Exterior true false false (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (-1 / 4), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (-1 / 4), (0), (-1), (-1 / 2)⟩ : Box) 4 cover3LLLLLRLRRLLLRRTree (by decide +kernel)


private theorem cover3LLLLLRLRRLLLR : Exterior true false false (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 3 = (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 3 = (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (-1 / 4), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 3 (hl.symm ▸ cover3LLLLLRLRRLLLRL) (hr.symm ▸ cover3LLLLLRLRRLLLRR)


private theorem cover3LLLLLRLRRLLL : Exterior true false false (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 2 = (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 2 = (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 2 (hl.symm ▸ cover3LLLLLRLRRLLLL) (hr.symm ▸ cover3LLLLLRLRRLLLR)

private def cover3LLLLLRLRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-29 / 48) true)
        (Tree.witness (89 / 96) false))
      (Tree.witness (167 / 192) false))
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.witness (29 / 32) false)
          (Tree.split
            (Tree.split
              (Tree.witness (57 / 64) false)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (43 / 48) false)))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.witness (167 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (41 / 48) false)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (27 / 32) false)))
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover3LLLLLRLRRLLR : Exterior true false false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 2 cover3LLLLLRLRRLLRTree (by decide +kernel)


private theorem cover3LLLLLRLRRLL : Exterior true false false (⟨(-1 / 2), (-1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (-1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 1 (hl.symm ▸ cover3LLLLLRLRRLLL) (hr.symm ▸ cover3LLLLLRLRRLLR)

private def cover3LLLLLRLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (23 / 96) false)
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (85 / 96) false))
                (Tree.witness (47 / 192) false))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (47 / 192) false)))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (43 / 192) false)
                (Tree.witness (43 / 192) false))
              (Tree.witness (43 / 192) false))
            (Tree.witness (-41 / 64) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (19 / 96) false)))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover3LLLLLRLRRLR : Exterior true false false (⟨(-1 / 4), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 4), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 1 cover3LLLLLRLRRLRTree (by decide +kernel)


private theorem cover3LLLLLRLRRL : Exterior true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(-1 / 2), (-1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(-1 / 4), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 (hl.symm ▸ cover3LLLLLRLRRLL) (hr.symm ▸ cover3LLLLLRLRRLR)

private def cover3LLLLLRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (163 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (41 / 48) false)
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (79 / 96) false)))
              (Tree.split
                (Tree.witness (83 / 96) false)
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (5 / 6) false)))))
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.witness (77 / 96) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (157 / 192) false))
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-19 / 192) true)
                      (Tree.witness (-43 / 64) true))
                    (Tree.witness (-23 / 192) true))))
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-65 / 96) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (41 / 48) false))
                (Tree.witness (-67 / 96) true))
              (Tree.witness (-67 / 96) true)))
          (Tree.witness (-48 / 37) false))
        (Tree.split
          (Tree.witness (163 / 192) false)
          (Tree.witness (51 / 64) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.split
                (Tree.witness (167 / 192) false)
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.witness (-50000000 / 38852541) false)))
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.witness (155 / 192) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-11 / 16) true)
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.split
          (Tree.split
            (Tree.witness (53 / 64) false)
            (Tree.split
              (Tree.witness (55 / 64) false)
              (Tree.witness (55 / 64) false)))
          (Tree.split
            (Tree.witness (151 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (25 / 32) false)
                (Tree.split
                  (Tree.witness (-47 / 64) true)
                  (Tree.witness (145 / 192) false)))
              (Tree.split
                (Tree.witness (151 / 192) false)
                (Tree.split
                  (Tree.witness (-73 / 96) true)
                  (Tree.witness (49 / 64) false)))))))))

private theorem cover3LLLLLRLRRRL : Exterior true false false (⟨(-1 / 2), (-1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (-1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 cover3LLLLLRLRRRLTree (by decide +kernel)

private def cover3LLLLLRLRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (13 / 64) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (1 / 6) false)
                  (Tree.witness (-64 / 49) false)))
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (-67 / 96) true)
                  (Tree.witness (-50000000 / 38852541) false))))
            (Tree.witness (-48 / 37) false))
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 6) false)
              (Tree.witness (-3 / 4) true))
            (Tree.witness (-47 / 64) true))))
      (Tree.split
        (Tree.witness (35 / 192) false)
        (Tree.split
          (Tree.witness (51 / 64) false)
          (Tree.witness (15679283 / 100000000) false))))
    (Tree.split
      (Tree.witness (-137 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (161 / 192) false)
              (Tree.split
                (Tree.witness (-67 / 96) true)
                (Tree.witness (13 / 16) false)))
            (Tree.split
              (Tree.witness (37 / 192) false)
              (Tree.split
                (Tree.witness (-23 / 32) true)
                (Tree.witness (5 / 6) false))))
          (Tree.witness (35 / 192) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (151 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-47 / 64) true)
                  (Tree.witness (-7 / 48) true))
                (Tree.witness (3 / 4) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-139 / 192) true)
                  (Tree.witness (-96 / 71) false))
                (Tree.witness (145 / 192) false))
              (Tree.split
                (Tree.witness (-145 / 192) true)
                (Tree.witness (37 / 48) false))))
          (Tree.split
            (Tree.split
              (Tree.witness (35 / 192) false)
              (Tree.split
                (Tree.witness (-149 / 192) true)
                (Tree.split
                  (Tree.witness (-35 / 48) true)
                  (Tree.split
                    (Tree.witness (71 / 96) false)
                    (Tree.witness (15679283 / 100000000) false)))))
            (Tree.witness (35 / 192) false))))))

private theorem cover3LLLLLRLRRRRL : Exterior true false false (⟨(-1 / 4), (0), (-1), (-3 / 4), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 4), (0), (-1), (-3 / 4), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 cover3LLLLLRLRRRRLTree (by decide +kernel)

private def cover3LLLLLRLRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (-145 / 192) true)))
      (Tree.witness (11 / 64) false))
    (Tree.split
      (Tree.witness (-143 / 192) true)
      (Tree.split
        (Tree.witness (-65 / 96) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-143 / 192) true)
                (Tree.witness (49 / 64) false))
              (Tree.split
                (Tree.witness (-37 / 48) true)
                (Tree.witness (151 / 192) false)))
            (Tree.witness (-47 / 64) true))
          (Tree.witness (-143 / 192) true)))))

private theorem cover3LLLLLRLRRRRR : Exterior true false false (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 cover3LLLLLRLRRRRRTree (by decide +kernel)


private theorem cover3LLLLLRLRRRR : Exterior true false false (⟨(-1 / 4), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 = (⟨(-1 / 4), (0), (-1), (-3 / 4), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 = (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 4), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 (hl.symm ▸ cover3LLLLLRLRRRRL) (hr.symm ▸ cover3LLLLLRLRRRRR)


private theorem cover3LLLLLRLRRR : Exterior true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 = (⟨(-1 / 2), (-1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 = (⟨(-1 / 4), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 (hl.symm ▸ cover3LLLLLRLRRRL) (hr.symm ▸ cover3LLLLLRLRRRR)


private theorem cover3LLLLLRLRR : Exterior true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover3LLLLLRLRRL) (hr.symm ▸ cover3LLLLLRLRRR)


private theorem cover3LLLLLRLR : Exterior true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover3LLLLLRLRL) (hr.symm ▸ cover3LLLLLRLRR)


private theorem cover3LLLLLRL : Exterior true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover3LLLLLRLL) (hr.symm ▸ cover3LLLLLRLR)

private def cover3LLLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.witness (-17 / 24) true))
          (Tree.witness (-137 / 192) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (29 / 32) false)
          (Tree.split
            (Tree.split
              (Tree.witness (35 / 192) false)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (3 / 16) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (173 / 192) false))
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (83 / 96) false)
                  (Tree.witness (-50000000 / 38852541) false))
                (Tree.witness (157 / 192) false)))
            (Tree.witness (29 / 32) false))
          (Tree.split
            (Tree.witness (11 / 64) false)
            (Tree.split
              (Tree.witness (11 / 64) false)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (167 / 192) false)))))))
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (89 / 96) false)
              (Tree.witness (-119 / 192) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (155 / 192) false))
              (Tree.split
                (Tree.witness (-47 / 64) true)
                (Tree.split
                  (Tree.witness (41 / 48) false)
                  (Tree.witness (-192 / 139) false))))
            (Tree.split
              (Tree.split
                (Tree.witness (-71 / 96) true)
                (Tree.witness (77 / 96) false))
              (Tree.witness (-35 / 48) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (155 / 192) false)
                    (Tree.witness (15679283 / 100000000) false))))
              (Tree.witness (-47 / 64) true))
            (Tree.witness (-71 / 96) true))))))

private theorem cover3LLLLLRR : Exterior true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 cover3LLLLLRRTree (by decide +kernel)


private theorem cover3LLLLLR : Exterior true false false (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover3LLLLLRL) (hr.symm ▸ cover3LLLLLRR)


private theorem cover3LLLLL : Exterior true false false (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover3LLLLLL) (hr.symm ▸ cover3LLLLLR)

public theorem cover3LLLLL_checked : Exterior true false false (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := cover3LLLLL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLRTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLR_checked : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLRLTree : Tree :=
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
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-50000000 / 38852541) false))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-50000000 / 38852541) false))))
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLRL : Exterior false true false (⟨(-3 / 16), (-47 / 256), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-47 / 256), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLRRLTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLRRL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLRRRLTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLRRRL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLRRRRLLTree : Tree :=
  (Tree.split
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
            (Tree.witness (-1638027 / 6250000) true)))))
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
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
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.witness (25000000 / 5300587) true))
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.witness (192 / 41) true)))
                      (Tree.witness (-1638027 / 6250000) true))))))
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-50000000 / 38852541) false))
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-50000000 / 38852541) false)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-50000000 / 38852541) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-50000000 / 38852541) false)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (25000000 / 5300587) true)
                            (Tree.witness (-50000000 / 38852541) false))
                          (Tree.witness (25000000 / 5300587) true)))
                      (Tree.witness (25000000 / 5300587) true)))
                  (Tree.witness (-192 / 149) false))))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-50000000 / 38852541) false))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 149) false)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.split
                      (Tree.witness (-50000000 / 38852541) false)
                      (Tree.witness (-1638027 / 6250000) true)))
                  (Tree.witness (-50000000 / 38852541) false))))
            (Tree.witness (-1638027 / 6250000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLRRRRLL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLRRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLRRRRLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLRRRRLR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLRRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLRRRRL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (33 / 128), (17 / 64)⟩ : Box) 4 = (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (33 / 128), (17 / 64)⟩ : Box) 4 = (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (33 / 128), (17 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLRRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (-192 / 149) false)))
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
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-1638027 / 6250000) true)
                            (Tree.split
                              (Tree.witness (25000000 / 5300587) true)
                              (Tree.witness (-50000000 / 38852541) false)))
                          (Tree.split
                            (Tree.witness (-1638027 / 6250000) true)
                            (Tree.split
                              (Tree.witness (-1638027 / 6250000) true)
                              (Tree.split
                                (Tree.split
                                  (Tree.witness (-50000000 / 38852541) false)
                                  (Tree.witness (-1638027 / 6250000) true))
                                (Tree.witness (-192 / 149) false)))))
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.witness (15679283 / 100000000) false))
                        (Tree.witness (-1638027 / 6250000) true))))))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-50000000 / 38852541) false))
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
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (-1638027 / 6250000) true))))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLRRRRR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLRRRR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 3 = (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 3 = (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLRRR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 2 = (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 2 = (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLRR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 1 = (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 1 = (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 0 = (⟨(-3 / 16), (-47 / 256), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 0 = (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLRR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLR_checked : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-48 / 37) false)))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.split
                      (Tree.witness (-17 / 64) true)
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
                  (Tree.witness (-1638027 / 6250000) true))))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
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
                  (Tree.witness (-1638027 / 6250000) true))))))
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLLTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLL_checked : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-192 / 149) false)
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
                            (Tree.witness (-48 / 37) false))
                          (Tree.witness (-50000000 / 38852541) false)))))
                  (Tree.witness (-50000000 / 38852541) false))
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
                              (Tree.witness (-50000000 / 38852541) false)
                              (Tree.split
                                (Tree.witness (-50000000 / 38852541) false)
                                (Tree.split
                                  (Tree.witness (-1638027 / 6250000) true)
                                  (Tree.split
                                    (Tree.witness (-1638027 / 6250000) true)
                                    (Tree.witness (-50000000 / 38852541) false)))))
                            (Tree.witness (-48 / 37) false))
                          (Tree.witness (-50000000 / 38852541) false))
                        (Tree.split
                          (Tree.split
                            (Tree.split
                              (Tree.witness (-50000000 / 38852541) false)
                              (Tree.witness (192 / 41) true))
                            (Tree.split
                              (Tree.witness (15679283 / 100000000) false)
                              (Tree.split
                                (Tree.witness (-50000000 / 38852541) false)
                                (Tree.witness (15679283 / 100000000) false))))
                          (Tree.witness (-50000000 / 38852541) false)))))
                  (Tree.witness (-48 / 37) false))
                (Tree.witness (-50000000 / 38852541) false)))))
        (Tree.witness (-50000000 / 38852541) false))
      (Tree.witness (-50000000 / 38852541) false)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLLL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-50000000 / 38852541) false)))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (-50000000 / 18699419) true))
    (Tree.split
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
                      (Tree.split
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (-50000000 / 38852541) false))
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (-192 / 149) false)))
                      (Tree.witness (15679283 / 100000000) false)))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (-48 / 37) false))
                        (Tree.split
                          (Tree.split
                            (Tree.split
                              (Tree.witness (15679283 / 100000000) false)
                              (Tree.split
                                (Tree.split
                                  (Tree.split
                                    (Tree.witness (15679283 / 100000000) false)
                                    (Tree.split
                                      (Tree.witness (192 / 41) true)
                                      (Tree.witness (15679283 / 100000000) false)))
                                  (Tree.witness (25000000 / 5300587) true))
                                (Tree.witness (15679283 / 100000000) false)))
                            (Tree.witness (15679283 / 100000000) false))
                          (Tree.split
                            (Tree.split
                              (Tree.witness (15679283 / 100000000) false)
                              (Tree.split
                                (Tree.witness (-50000000 / 38852541) false)
                                (Tree.split
                                  (Tree.split
                                    (Tree.witness (15679283 / 100000000) false)
                                    (Tree.witness (-50000000 / 38852541) false))
                                  (Tree.split
                                    (Tree.witness (15679283 / 100000000) false)
                                    (Tree.witness (-50000000 / 38852541) false)))))
                            (Tree.witness (15679283 / 100000000) false))))
                      (Tree.witness (15679283 / 100000000) false)))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-48 / 37) false)))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (-50000000 / 38852541) false)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) 0 = (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) 0 = (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLLR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLL_checked : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLL
private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLLLLLLTree : Tree :=
  (Tree.witness (-50000000 / 38852541) false)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLLLLLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLLLLLRLTree : Tree :=
  (Tree.witness (-50000000 / 38852541) false)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLLLLLRL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLLLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLLLLLRRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-50000000 / 38852541) false)
    (Tree.split
      (Tree.witness (-192 / 149) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 149) false)
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.witness (-60607241 / 100000000) true)))))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.split
                        (Tree.witness (-48 / 37) false)
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.witness (-192 / 149) false))))))
          (Tree.witness (-50000000 / 38852541) false))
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
                        (Tree.witness (-13 / 48) true))
                      (Tree.witness (-48 / 37) false))
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.witness (-39 / 64) true))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.split
                          (Tree.witness (-13 / 48) true)
                          (Tree.witness (-60607241 / 100000000) true)))
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-17 / 64) true)))
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true)))))
          (Tree.witness (-50000000 / 38852541) false)))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLLLLLRRLLL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (19 / 32), (77 / 128), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (19 / 32), (77 / 128), (17 / 64), (9 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLLLLLRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLLLLLRRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (-50000000 / 38852541) false)
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.witness (-48 / 37) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-17 / 64) true))
                      (Tree.witness (-48 / 37) false))
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-59 / 96) true)
                      (Tree.witness (-48 / 37) false))
                    (Tree.witness (-60607241 / 100000000) true)))))
            (Tree.witness (-48 / 37) false))
          (Tree.witness (-50000000 / 38852541) false)))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLLLLLRRLLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLLLLLRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLLLLLRRLL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 3 = (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (19 / 32), (77 / 128), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 3 = (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLLLLLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLLLLLRRLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLLLLLRRLRTree : Tree :=
  (Tree.witness (-50000000 / 38852541) false)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLLLLLRRLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (69 / 128), (35 / 64), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (69 / 128), (35 / 64), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLLLLLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLLLLLRRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 2 = (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 2 = (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (69 / 128), (35 / 64), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLLLLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLLLLLRRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLLLLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.split
                    (Tree.witness (-48 / 37) false)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.split
                    (Tree.witness (-192 / 149) false)
                    (Tree.witness (-119 / 192) true))))
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (-60607241 / 100000000) true)))))
    (Tree.witness (-50000000 / 38852541) false))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLLLLLRRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLLLLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLLLLLRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 1 = (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 1 = (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLLLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLLLLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLLLLLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 0 = (⟨(-3 / 16), (-23 / 128), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 0 = (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLLLLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (1 / 4), (9 / 32)⟩ : Box) 4 = (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (1 / 4), (9 / 32)⟩ : Box) 4 = (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (1 / 4), (9 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLLLLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLLLLRTree : Tree :=
  (Tree.witness (-48 / 37) false)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLLLLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLLLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 3 = (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 3 = (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLLLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLLLRTree : Tree :=
  (Tree.witness (-50000000 / 38852541) false)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLLLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (35 / 64), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (35 / 64), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 2 = (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 2 = (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (35 / 64), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.split
                    (Tree.witness (-192 / 149) false)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.witness (-48 / 37) false))
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (-60607241 / 100000000) true)))))
    (Tree.witness (-50000000 / 38852541) false))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 1 = (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 1 = (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLRLLLLTree : Tree :=
  (Tree.witness (-60607241 / 100000000) true)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLRLLLL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLRLLLRLLLLTree : Tree :=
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
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-17 / 64) true)))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-59 / 96) true)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-13 / 48) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true)))))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLRLLLRLLLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (19 / 32), (77 / 128), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (19 / 32), (77 / 128), (17 / 64), (9 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLRLLLRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLRLLLRLLLRTree : Tree :=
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
                  (Tree.witness (-17 / 64) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.witness (-59 / 96) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-59 / 96) true))))
            (Tree.split
              (Tree.witness (-59 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-59 / 96) true)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.split
                        (Tree.witness (-48 / 37) false)
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.witness (-48 / 37) false)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-59 / 96) true)
                      (Tree.witness (-17 / 64) true)))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-59 / 96) true)
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.witness (-60607241 / 100000000) true))))))
          (Tree.witness (-48 / 37) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-59 / 96) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.split
                          (Tree.witness (-17 / 64) true)
                          (Tree.witness (-60607241 / 100000000) true)))
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-17 / 64) true)))
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (15679283 / 100000000) false))))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLRLLLRLLLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLRLLLRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLRLLLRLLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 3 = (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (19 / 32), (77 / 128), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 3 = (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLRLLLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLRLLLRLLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLRLLLRLLRTree : Tree :=
  (Tree.witness (-60607241 / 100000000) true)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLRLLLRLLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (69 / 128), (35 / 64), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (69 / 128), (35 / 64), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLRLLLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLRLLLRLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 2 = (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 2 = (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (69 / 128), (35 / 64), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLRLLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLRLLLRLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLRLLLRLRTree : Tree :=
  (Tree.witness (-60607241 / 100000000) true)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLRLLLRLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLRLLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLRLLLRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 1 = (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 1 = (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLRLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLRLLLRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLRLLLRRTree : Tree :=
  (Tree.witness (-60607241 / 100000000) true)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLRLLLRR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLRLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLRLLLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 0 = (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 0 = (⟨(-21 / 128), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLRLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLRLLL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (1 / 4), (9 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (1 / 4), (9 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (1 / 4), (9 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLRLLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLRLLRTree : Tree :=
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
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-1638027 / 6250000) true)
                            (Tree.split
                              (Tree.split
                                (Tree.split
                                  (Tree.witness (29 / 192) false)
                                  (Tree.witness (-1638027 / 6250000) true))
                                (Tree.witness (-17 / 64) true))
                              (Tree.witness (-192 / 149) false)))
                          (Tree.split
                            (Tree.witness (-17 / 64) true)
                            (Tree.split
                              (Tree.witness (15679283 / 100000000) false)
                              (Tree.witness (-59 / 96) true)))))
                      (Tree.witness (29 / 192) false))
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.split
                          (Tree.split
                            (Tree.split
                              (Tree.split
                                (Tree.split
                                  (Tree.witness (-119 / 192) true)
                                  (Tree.witness (-17 / 64) true))
                                (Tree.witness (-48 / 37) false))
                              (Tree.witness (-192 / 149) false))
                            (Tree.split
                              (Tree.split
                                (Tree.witness (-59 / 96) true)
                                (Tree.split
                                  (Tree.witness (15679283 / 100000000) false)
                                  (Tree.split
                                    (Tree.witness (-48 / 37) false)
                                    (Tree.witness (-119 / 192) true))))
                              (Tree.witness (-60607241 / 100000000) true)))
                          (Tree.witness (-59 / 96) true)))
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.split
                          (Tree.witness (-48 / 37) false)
                          (Tree.witness (15679283 / 100000000) false))))
                    (Tree.witness (-119 / 192) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-119 / 192) true))))
            (Tree.witness (29 / 192) false))
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-119 / 192) true)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.witness (-5 / 8) true))
                (Tree.witness (15679283 / 100000000) false))))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLRLLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLRLL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLRLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLRLRTree : Tree :=
  (Tree.witness (-60607241 / 100000000) true)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLRLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (35 / 64), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (35 / 64), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 2 = (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 2 = (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (35 / 64), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLRRTree : Tree :=
  (Tree.witness (-60607241 / 100000000) true)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 1 = (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 1 = (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 0 = (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 0 = (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRLR)

public theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRL_checked : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRL
private def cover5LLRRRRRRRRRRLRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (48 / 11) true)
    (Tree.split
      (Tree.witness (96 / 23) true)
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 47) true)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 47) true)
              (Tree.witness (-47 / 64) true))
            (Tree.witness (-3 / 4) true)))
        (Tree.witness (192 / 47) true))))

private theorem cover5LLRRRRRRRRRRLRLRR : Exterior false true false (⟨(-1 / 8), (0), (-1 / 8), (0), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (0), (-1 / 8), (0), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 2 cover5LLRRRRRRRRRRLRLRRTree (by decide +kernel)

public theorem cover5LLRRRRRRRRRRLRLRR_checked : Exterior false true false (⟨(-1 / 8), (0), (-1 / 8), (0), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := cover5LLRRRRRRRRRRLRLRR
private def cover5RLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (1 / 4) false)
            (Tree.witness (192 / 65) false))
          (Tree.witness (23 / 96) false))
        (Tree.witness (32 / 11) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (49 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 65) false)
                (Tree.witness (-115 / 192) true))
              (Tree.witness (23 / 96) false)))
          (Tree.witness (49 / 192) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 71) false)
              (Tree.split
                (Tree.witness (64 / 23) false)
                (Tree.split
                  (Tree.witness (23 / 96) false)
                  (Tree.witness (96 / 37) false))))
            (Tree.witness (192 / 73) false))
          (Tree.witness (192 / 71) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (5 / 24) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (31 / 192) false)
                (Tree.witness (192 / 71) false))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.witness (96 / 35) false)
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (31 / 192) false)))
      (Tree.split
        (Tree.witness (7 / 32) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (19 / 96) false)
                  (Tree.witness (96 / 37) false))
                (Tree.split
                  (Tree.witness (13 / 64) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (48 / 19) false)
                        (Tree.split
                          (Tree.witness (192 / 77) false)
                          (Tree.witness (7 / 32) false)))
                      (Tree.witness (12 / 5) false))
                    (Tree.witness (16 / 7) false))))
              (Tree.split
                (Tree.witness (17 / 96) false)
                (Tree.witness (37 / 192) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 37) false)
                (Tree.split
                  (Tree.witness (19 / 96) false)
                  (Tree.witness (32 / 13) false)))
              (Tree.witness (3 / 16) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (37 / 192) false)
                (Tree.witness (13 / 64) false))
              (Tree.witness (31 / 192) false))
            (Tree.split
              (Tree.split
                (Tree.witness (11 / 64) false)
                (Tree.witness (35 / 192) false))
              (Tree.witness (15679283 / 100000000) false)))))))

private theorem cover5RLLLLLL : Exterior false true false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 cover5RLLLLLLTree (by decide +kernel)

private def cover5RLLLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (192) true)
        (Tree.split
          (Tree.witness (3) false)
          (Tree.witness (192) true)))
      (Tree.witness (192 / 71) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-9 / 16) true)
            (Tree.split
              (Tree.witness (192 / 5) true)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-19 / 32) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (96 / 37) false)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.witness (64 / 27) false)))

private theorem cover5RLLLLLRL : Exterior false true false (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 cover5RLLLLLRLTree (by decide +kernel)

private def cover5RLLLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (11 / 48) false)
          (Tree.split
            (Tree.witness (-24 / 7) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 29) false)
                (Tree.witness (17 / 96) false))
              (Tree.witness (-192 / 49) false))))
        (Tree.split
          (Tree.witness (19 / 96) false)
          (Tree.split
            (Tree.witness (-32 / 9) false)
            (Tree.split
              (Tree.witness (1 / 6) false)
              (Tree.witness (-48 / 13) false)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (192 / 71) false))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.witness (96 / 5) true)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (192 / 17) true))))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (64 / 3) true)
                (Tree.witness (192 / 73) false)))
            (Tree.witness (15679283 / 100000000) false)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (23 / 96) false)
          (Tree.witness (-35 / 64) true))
        (Tree.split
          (Tree.witness (43 / 192) false)
          (Tree.split
            (Tree.witness (-113 / 192) true)
            (Tree.witness (-7 / 12) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 17) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 13) true)
                  (Tree.witness (13 / 64) false))
                (Tree.witness (192 / 77) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (11 / 64) false)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.split
                (Tree.witness (35 / 192) false)
                (Tree.split
                  (Tree.witness (64 / 7) true)
                  (Tree.witness (15679283 / 100000000) false)))))
          (Tree.witness (32 / 3) true))
        (Tree.split
          (Tree.split
            (Tree.witness (12 / 5) false)
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 17) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (64 / 7) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (35 / 192) false)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (96 / 11) true)
                  (Tree.witness (24 / 11) false)))))))))

private theorem cover5RLLLLLRR : Exterior false true false (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 cover5RLLLLLRRTree (by decide +kernel)


private theorem cover5RLLLLLR : Exterior false true false (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover5RLLLLLRL) (hr.symm ▸ cover5RLLLLLRR)


private theorem cover5RLLLLL : Exterior false true false (⟨(0), (1 / 2), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 2), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover5RLLLLLL) (hr.symm ▸ cover5RLLLLLR)

private def cover5RLLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (16 / 5) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (16 / 5) false)
              (Tree.witness (15 / 64) false))
            (Tree.witness (96 / 35) false))
          (Tree.witness (192 / 61) false))
        (Tree.witness (192 / 67) false)))
    (Tree.split
      (Tree.split
        (Tree.witness (5 / 24) false)
        (Tree.witness (11 / 64) false))
      (Tree.split
        (Tree.witness (15 / 64) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 37) false)
              (Tree.witness (31 / 192) false))
            (Tree.split
              (Tree.witness (192 / 71) false)
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 17) false)
              (Tree.witness (11 / 64) false))
            (Tree.witness (64 / 25) false))))))

private theorem cover5RLLLLRL : Exterior false true false (⟨(1 / 2), (1), (-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false true false (⟨(1 / 2), (1), (-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 cover5RLLLLRLTree (by decide +kernel)

private def cover5RLLLLRRLTree : Tree :=
  (Tree.split
    (Tree.witness (192 / 65) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (48 / 19) false)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (192 / 73) false)
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.witness (96 / 37) false))
      (Tree.witness (192 / 71) false)))

private theorem cover5RLLLLRRL : Exterior false true false (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false true false (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 cover5RLLLLRRLTree (by decide +kernel)

private def cover5RLLLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (41 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-24 / 7) false)
              (Tree.split
                (Tree.witness (35 / 192) false)
                (Tree.witness (3) false)))
            (Tree.split
              (Tree.witness (-192 / 55) false)
              (Tree.witness (8 / 3) false)))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (-64 / 17) false)
              (Tree.split
                (Tree.witness (31 / 192) false)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-48 / 13) false)))))))
      (Tree.split
        (Tree.split
          (Tree.witness (96 / 29) false)
          (Tree.witness (3 / 16) false))
        (Tree.split
          (Tree.witness (192 / 67) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-32 / 23) true)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.witness (-64 / 45) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-96 / 25) false))
                (Tree.witness (8 / 3) false)))))))
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.witness (64 / 23) false)
          (Tree.witness (15679283 / 100000000) false)))
      (Tree.witness (192 / 71) false)))

private theorem cover5RLLLLRRRL : Exterior false true false (⟨(1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) :=
  check_sound false true false (⟨(1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 cover5RLLLLRRRLTree (by decide +kernel)

private def cover5RLLLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (23 / 96) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-55 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (8 / 3) false)
                  (Tree.witness (-115 / 192) true))
                (Tree.witness (8 / 3) false)))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.split
            (Tree.witness (-96 / 23) false)
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 79) false)
          (Tree.split
            (Tree.witness (11 / 48) false)
            (Tree.witness (7 / 32) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 77) false)
            (Tree.witness (-29 / 48) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 127) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (13 / 64) false)
                  (Tree.witness (-4) false))
                (Tree.witness (-96 / 59) true)))
            (Tree.witness (-19 / 32) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (8 / 3) false)
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.witness (192 / 79) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (11 / 64) false)
                (Tree.witness (64 / 27) false))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (31 / 192) false)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (192 / 83) false)))))
      (Tree.witness (16 / 7) false)))

private theorem cover5RLLLLRRRR : Exterior false true false (⟨(1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) :=
  check_sound false true false (⟨(1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 cover5RLLLLRRRRTree (by decide +kernel)


private theorem cover5RLLLLRRR : Exterior false true false (⟨(1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover5RLLLLRRRL) (hr.symm ▸ cover5RLLLLRRRR)


private theorem cover5RLLLLRR : Exterior false true false (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover5RLLLLRRL) (hr.symm ▸ cover5RLLLLRRR)


private theorem cover5RLLLLR : Exterior false true false (⟨(1 / 2), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(1 / 2), (1), (-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(1 / 2), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover5RLLLLRL) (hr.symm ▸ cover5RLLLLRR)


private theorem cover5RLLLL : Exterior false true false (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(0), (1 / 2), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(1 / 2), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover5RLLLLL) (hr.symm ▸ cover5RLLLLR)

private def cover5RLLLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 37) false)
            (Tree.split
              (Tree.witness (-23 / 96) true)
              (Tree.witness (48 / 19) false)))
          (Tree.witness (48 / 19) false))
        (Tree.witness (48 / 19) false))
      (Tree.split
        (Tree.witness (-59 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 29) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (64 / 59) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 19) false)
                (Tree.witness (-65 / 192) true))
              (Tree.witness (12 / 5) false))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (96 / 43) false))))))
    (Tree.split
      (Tree.witness (12 / 5) false)
      (Tree.split
        (Tree.split
          (Tree.witness (91 / 192) false)
          (Tree.witness (192 / 85) false))
        (Tree.witness (64 / 29) false))))

private theorem cover5RLLLRLLL : Exterior false true false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 cover5RLLLRLLLTree (by decide +kernel)

private def cover5RLLLRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-1 / 4) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (12 / 5) false))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (5 / 48) false)
            (Tree.witness (192 / 83) false))
          (Tree.witness (17 / 192) false))
        (Tree.split
          (Tree.witness (192 / 83) false)
          (Tree.witness (15679283 / 100000000) false))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5RLLLRLLRL : Exterior false true false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 cover5RLLLRLLRLTree (by decide +kernel)

private def cover5RLLLRLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 85) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1 / 4) true)
                (Tree.split
                  (Tree.witness (192 / 79) false)
                  (Tree.witness (15679283 / 100000000) false))))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 85) false)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1 / 4) true)
                        (Tree.witness (17 / 96) false))
                      (Tree.witness (-1638027 / 6250000) true))))
                (Tree.split
                  (Tree.witness (192 / 83) false)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (3 / 16) false)
                      (Tree.witness (-1638027 / 6250000) true)))))
              (Tree.split
                (Tree.split
                  (Tree.witness (16 / 7) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (96 / 43) false)
                            (Tree.witness (15679283 / 100000000) false))
                          (Tree.witness (24 / 11) false))))))
                (Tree.split
                  (Tree.witness (192 / 83) false)
                  (Tree.split
                    (Tree.witness (192 / 85) false)
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (64 / 29) false))))))
            (Tree.witness (64 / 31) false))))
      (Tree.split
        (Tree.witness (96 / 41) false)
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 83) false)
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.witness (24 / 11) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 83) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 79) false)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (96 / 43) false))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 83) false)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (64 / 29) false))
              (Tree.witness (64 / 29) false))
            (Tree.witness (192 / 91) false))))
      (Tree.witness (64 / 29) false)))

private theorem cover5RLLLRLLRRL : Exterior false true false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 0 cover5RLLLRLLRRLTree (by decide +kernel)

private def cover5RLLLRLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (95 / 192) false))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.witness (32 / 15) false)
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 29) false)
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.witness (191 / 192) true))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (64 / 31) false))
            (Tree.witness (-65 / 192) true))))
      (Tree.split
        (Tree.witness (24 / 11) false)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (96 / 47) false)))))

private theorem cover5RLLLRLLRRR : Exterior false true false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 0 cover5RLLLRLLRRRTree (by decide +kernel)


private theorem cover5RLLLRLLRR : Exterior false true false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover5RLLLRLLRRL) (hr.symm ▸ cover5RLLLRLLRRR)


private theorem cover5RLLLRLLR : Exterior false true false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover5RLLLRLLRL) (hr.symm ▸ cover5RLLLRLLRR)


private theorem cover5RLLLRLL : Exterior false true false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover5RLLLRLLL) (hr.symm ▸ cover5RLLLRLLR)

private def cover5RLLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (64 / 27) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 79) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (64 / 27) false))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (16 / 7) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 85) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-1) true)
                          (Tree.witness (48 / 23) false))
                        (Tree.witness (-1 / 3) true)))
                    (Tree.split
                      (Tree.witness (-1 / 3) true)
                      (Tree.witness (-1) true))))
                (Tree.witness (96 / 43) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 29) false)
                  (Tree.witness (-31 / 96) true))
                (Tree.witness (24 / 11) false))))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 83) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (12 / 5) false)
                  (Tree.witness (-1 / 3) true))
                (Tree.witness (96 / 41) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 41) false)
                  (Tree.witness (-1) true))
                (Tree.witness (192 / 83) false))
              (Tree.witness (64 / 31) false)))))
      (Tree.witness (96 / 43) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 41) false)
              (Tree.witness (17 / 192) false))
            (Tree.split
              (Tree.witness (24 / 11) false)
              (Tree.split
                (Tree.witness (1 / 16) false)
                (Tree.split
                  (Tree.witness (19 / 192) false)
                  (Tree.witness (1 / 16) false)))))
          (Tree.split
            (Tree.witness (3 / 32) false)
            (Tree.split
              (Tree.witness (192 / 85) false)
              (Tree.witness (5 / 96) false))))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (48 / 23) false))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (192 / 89) false))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 64) false)
                (Tree.witness (192 / 91) false))
              (Tree.witness (1 / 192) false)))))
      (Tree.split
        (Tree.witness (24 / 11) false)
        (Tree.split
          (Tree.witness (2) false)
          (Tree.witness (96 / 47) false)))))

private theorem cover5RLLLRLR : Exterior false true false (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 cover5RLLLRLRTree (by decide +kernel)


private theorem cover5RLLLRL : Exterior false true false (⟨(0), (1 / 2), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 2), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover5RLLLRLL) (hr.symm ▸ cover5RLLLRLR)

private def cover5RLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 23) false)
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 29) true)
              (Tree.witness (192 / 83) false))
            (Tree.witness (64 / 25) false)))
        (Tree.witness (192 / 83) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 13) false)
                (Tree.witness (7 / 96) false))
              (Tree.witness (17 / 192) false))
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 35) false)
                (Tree.witness (7 / 96) false))
              (Tree.witness (3 / 32) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (16 / 7) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (64 / 29) false))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (96 / 41) false))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (192 / 83) false)
                (Tree.witness (-19 / 64) true)))))
        (Tree.split
          (Tree.witness (96 / 43) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (63 / 64) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (24 / 11) false))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (2) false)))
              (Tree.witness (192 / 97) false))
            (Tree.witness (64 / 31) false)))))
    (Tree.split
      (Tree.witness (192 / 85) false)
      (Tree.split
        (Tree.split
          (Tree.witness (7 / 96) false)
          (Tree.witness (1 / 32) false))
        (Tree.witness (32 / 15) false))))

private theorem cover5RLLLRR : Exterior false true false (⟨(1 / 2), (1), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(1 / 2), (1), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 cover5RLLLRRTree (by decide +kernel)


private theorem cover5RLLLR : Exterior false true false (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(0), (1 / 2), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(1 / 2), (1), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover5RLLLRL) (hr.symm ▸ cover5RLLLRR)


private theorem cover5RLLL : Exterior false true false (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover5RLLLL) (hr.symm ▸ cover5RLLLR)

public theorem cover5RLLL_checked : Exterior false true false (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) := cover5RLLL

end CFM.Six.PhaseCover
