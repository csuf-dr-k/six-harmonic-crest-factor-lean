module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover3LLLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (79 / 96) false)
    (Tree.witness (79 / 96) false))

private theorem cover3LLLRLL : Exterior true false false (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true false false (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 cover3LLLRLLTree (by decide +kernel)

private def cover3LLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (169 / 192) false)
      (Tree.split
        (Tree.split
          (Tree.witness (77 / 96) false)
          (Tree.witness (-15 / 32) true))
        (Tree.witness (149 / 192) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (55 / 64) false)
          (Tree.split
            (Tree.split
              (Tree.witness (83 / 96) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) false)
                  (Tree.split
                    (Tree.witness (5 / 6) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (5 / 6) false)
                        (Tree.witness (32 / 7) false))
                      (Tree.split
                        (Tree.witness (163 / 192) false)
                        (Tree.witness (96 / 23) false)))))
                (Tree.witness (64 / 15) false)))
            (Tree.split
              (Tree.witness (167 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-19 / 32) true)
                        (Tree.witness (25000000 / 5300587) false))
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.split
                    (Tree.witness (27 / 32) false)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.split
                  (Tree.witness (48 / 11) false)
                  (Tree.witness (157 / 192) false))))))
        (Tree.split
          (Tree.witness (37 / 48) false)
          (Tree.split
            (Tree.split
              (Tree.witness (151 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (5 / 6) false)
                  (Tree.witness (73 / 96) false))
                (Tree.witness (47 / 64) false)))
            (Tree.split
              (Tree.witness (51 / 64) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (19 / 24) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (35 / 192) false)
                        (Tree.split
                          (Tree.witness (-67 / 96) true)
                          (Tree.witness (25 / 32) false)))
                      (Tree.witness (-43 / 64) true)))
                  (Tree.witness (151 / 192) false))
                (Tree.witness (145 / 192) false))))))
      (Tree.split
        (Tree.split
          (Tree.witness (73 / 96) false)
          (Tree.split
            (Tree.split
              (Tree.witness (19 / 24) false)
              (Tree.witness (96 / 25) false))
            (Tree.split
              (Tree.witness (-9 / 16) true)
              (Tree.witness (192 / 53) false))))
        (Tree.witness (35 / 48) false))))

private theorem cover3LLLRLRL : Exterior true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 cover3LLLRLRLTree (by decide +kernel)

private def cover3LLLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (167 / 192) false)
      (Tree.split
        (Tree.witness (-47 / 96) true)
        (Tree.witness (25 / 32) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (163 / 192) false)
          (Tree.witness (-19 / 32) true))
        (Tree.split
          (Tree.witness (149 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (51 / 64) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-125 / 192) true)
                  (Tree.witness (19 / 24) false))
                (Tree.witness (49 / 64) false)))
            (Tree.witness (13 / 16) false))))
      (Tree.split
        (Tree.split
          (Tree.witness (37 / 48) false)
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (143 / 192) false))))

private theorem cover3LLLRLRR : Exterior true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 cover3LLLRLRRTree (by decide +kernel)


private theorem cover3LLLRLR : Exterior true false false (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover3LLLRLRL) (hr.symm ▸ cover3LLLRLRR)


private theorem cover3LLLRL : Exterior true false false (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover3LLLRLL) (hr.symm ▸ cover3LLLRLR)

private def cover3LLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-7 / 32) true)
      (Tree.witness (-7 / 24) true))
    (Tree.split
      (Tree.split
        (Tree.witness (3 / 4) false)
        (Tree.witness (-192 / 49) true))
      (Tree.witness (2 / 3) false)))

private theorem cover3LLLRRLL : Exterior true false false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 cover3LLLRRLLTree (by decide +kernel)

private def cover3LLLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25 / 32) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (155 / 192) false))
          (Tree.witness (53 / 64) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-1 / 4) true)
            (Tree.witness (25 / 32) false))
          (Tree.witness (13 / 16) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 55) true)
                    (Tree.witness (27 / 32) false))
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (53 / 64) false)))
                (Tree.witness (-192 / 49) true))
              (Tree.split
                (Tree.witness (49 / 64) false)
                (Tree.witness (-1638027 / 6250000) true)))))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (79 / 96) false))
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (5 / 6) false)))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-1638027 / 6250000) true))))))
    (Tree.split
      (Tree.witness (139 / 192) false)
      (Tree.witness (-21 / 64) true)))

private theorem cover3LLLRRLRL : Exterior true false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 3 cover3LLLRRLRLTree (by decide +kernel)

private def cover3LLLRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (73 / 96) false)
            (Tree.split
              (Tree.split
                (Tree.witness (23 / 32) false)
                (Tree.witness (-64 / 17) true))
              (Tree.witness (131 / 192) false)))
          (Tree.witness (3 / 4) false))
        (Tree.witness (3 / 4) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 25) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 49) true)
              (Tree.split
                (Tree.witness (137 / 192) false)
                (Tree.witness (-192 / 41) true)))
            (Tree.split
              (Tree.witness (-192 / 119) false)
              (Tree.split
                (Tree.witness (131 / 192) false)
                (Tree.witness (-96 / 23) true)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 13) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-192 / 41) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-64 / 17) true)
                    (Tree.witness (149 / 192) false))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-3 / 2) false))
                    (Tree.witness (49 / 64) false)))
                (Tree.witness (-64 / 15) true))
              (Tree.witness (3 / 4) false))
            (Tree.split
              (Tree.witness (-48 / 31) false)
              (Tree.witness (11 / 16) false))))))
    (Tree.witness (137 / 192) false))

private theorem cover3LLLRRLRR : Exterior true false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 cover3LLLRRLRRTree (by decide +kernel)


private theorem cover3LLLRRLR : Exterior true false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover3LLLRRLRL) (hr.symm ▸ cover3LLLRRLRR)


private theorem cover3LLLRRL : Exterior true false false (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover3LLLRRLL) (hr.symm ▸ cover3LLLRRLR)

private def cover3LLLRRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (47 / 64) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-43 / 192) true)
              (Tree.witness (17 / 24) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (149 / 192) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (45 / 64) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (17 / 24) false)
                    (Tree.split
                      (Tree.witness (35 / 48) false)
                      (Tree.split
                        (Tree.witness (7 / 64) false)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-19 / 24) true)
                            (Tree.split
                              (Tree.witness (17 / 24) false)
                              (Tree.witness (-79 / 96) true)))
                          (Tree.witness (67 / 96) false)))))
                  (Tree.split
                    (Tree.witness (-23 / 96) true)
                    (Tree.split
                      (Tree.witness (-23 / 96) true)
                      (Tree.split
                        (Tree.witness (-15 / 64) true)
                        (Tree.split
                          (Tree.witness (-96 / 65) false)
                          (Tree.witness (-1 / 4) true))))))
                (Tree.witness (65 / 96) false)))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.witness (2 / 3) false)))

private theorem cover3LLLRRRL : Exterior true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 cover3LLLRRRLTree (by decide +kernel)

private def cover3LLLRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (5 / 48) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.witness (5 / 64) false)
            (Tree.witness (157 / 192) false)))
        (Tree.witness (7 / 96) false))
      (Tree.witness (-9 / 32) true))
    (Tree.split
      (Tree.split
        (Tree.witness (17 / 24) false)
        (Tree.witness (5 / 96) false))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover3LLLRRRRL : Exterior true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 3 cover3LLLRRRRLTree (by decide +kernel)

private def cover3LLLRRRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (145 / 192) false)
      (Tree.witness (71 / 96) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (5 / 48) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-96 / 67) false)
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.witness (13 / 192) false)))
          (Tree.witness (1 / 12) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (23 / 32) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (5 / 48) false)
                  (Tree.split
                    (Tree.witness (-157 / 192) true)
                    (Tree.witness (11 / 96) false)))
                (Tree.split
                  (Tree.witness (19 / 192) false)
                  (Tree.witness (-157 / 192) true))))
            (Tree.split
              (Tree.witness (-32 / 21) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 131) false)
                    (Tree.witness (5 / 64) false))
                  (Tree.split
                    (Tree.witness (-16 / 11) false)
                    (Tree.witness (131 / 192) false)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 133) false)
                    (Tree.witness (13 / 192) false))
                  (Tree.witness (-3 / 2) false)))))
          (Tree.witness (11 / 16) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (49 / 64) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (11 / 192) false)
                  (Tree.witness (149 / 192) false))
                (Tree.witness (73 / 96) false))
              (Tree.witness (1 / 16) false)))
          (Tree.witness (17 / 24) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (23 / 32) false)
              (Tree.witness (-157 / 192) true))
            (Tree.witness (-48 / 31) false))
          (Tree.witness (11 / 16) false)))))

private theorem cover3LLLRRRRRLL : Exterior true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 cover3LLLRRRRRLLTree (by decide +kernel)

private def cover3LLLRRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-48 / 31) false)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 119) false)
          (Tree.split
            (Tree.witness (11 / 16) false)
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.split
          (Tree.witness (-32 / 21) false)
          (Tree.witness (43 / 64) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-96 / 59) false)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-32 / 21) false))
                (Tree.witness (-192 / 121) false))
              (Tree.split
                (Tree.witness (5 / 96) false)
                (Tree.split
                  (Tree.witness (5 / 192) false)
                  (Tree.witness (-96 / 61) false))))
            (Tree.split
              (Tree.witness (-64 / 39) false)
              (Tree.split
                (Tree.witness (-31 / 96) true)
                (Tree.witness (-192 / 115) false))))
          (Tree.witness (7 / 192) false))
        (Tree.split
          (Tree.witness (-64 / 41) false)
          (Tree.split
            (Tree.witness (133 / 192) false)
            (Tree.split
              (Tree.witness (-192 / 115) false)
              (Tree.split
                (Tree.witness (-21 / 64) true)
                (Tree.witness (-192 / 113) false))))))))

private theorem cover3LLLRRRRRLR : Exterior true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 0 cover3LLLRRRRRLRTree (by decide +kernel)


private theorem cover3LLLRRRRRL : Exterior true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover3LLLRRRRRLL) (hr.symm ▸ cover3LLLRRRRRLR)

private def cover3LLLRRRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (11 / 16) false)
    (Tree.split
      (Tree.witness (127 / 192) false)
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-73 / 192) true)
          (Tree.witness (121 / 192) false)))))

private theorem cover3LLLRRRRRR : Exterior true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) 4 cover3LLLRRRRRRTree (by decide +kernel)


private theorem cover3LLLRRRRR : Exterior true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover3LLLRRRRRL) (hr.symm ▸ cover3LLLRRRRRR)


private theorem cover3LLLRRRR : Exterior true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover3LLLRRRRL) (hr.symm ▸ cover3LLLRRRRR)


private theorem cover3LLLRRR : Exterior true false false (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover3LLLRRRL) (hr.symm ▸ cover3LLLRRRR)


private theorem cover3LLLRR : Exterior true false false (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover3LLLRRL) (hr.symm ▸ cover3LLLRRR)


private theorem cover3LLLR : Exterior true false false (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover3LLLRL) (hr.symm ▸ cover3LLLRR)

public theorem cover3LLLR_checked : Exterior true false false (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) := cover3LLLR
private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.witness (-96 / 37) true))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-27 / 64), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-27 / 64), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 2 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 13) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (64 / 13) true)))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (64 / 13) true))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (64 / 13) true)
                (Tree.split
                  (Tree.witness (64 / 13) true)
                  (Tree.witness (-192 / 73) true)))))
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.witness (25000000 / 5300587) true))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRLLLL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (33 / 64), (7 / 32), (15 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (33 / 64), (7 / 32), (15 / 64)⟩ : Box) 1 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRLLLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (64 / 13) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (64 / 13) true)))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-96 / 37) true))
            (Tree.witness (64 / 13) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-115 / 192) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-19 / 32) true)
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.split
              (Tree.witness (64 / 13) true)
              (Tree.split
                (Tree.witness (-19 / 32) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-17 / 64) true))))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-96 / 37) true))
            (Tree.split
              (Tree.witness (64 / 13) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-96 / 37) true)
                      (Tree.witness (-19 / 32) true))
                    (Tree.witness (-19 / 32) true))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-96 / 37) true)
                      (Tree.witness (24 / 5) true))
                    (Tree.split
                      (Tree.witness (-96 / 37) true)
                      (Tree.witness (-115 / 192) true)))
                  (Tree.witness (-1638027 / 6250000) true)))))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 73) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-192 / 73) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 13) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-29 / 48) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-115 / 192) true))))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (24 / 5) true))
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-19 / 32) true))))))))
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRLLLRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-27 / 64), (-53 / 128), (15 / 32), (31 / 64), (1 / 2), (33 / 64), (7 / 32), (15 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-27 / 64), (-53 / 128), (15 / 32), (31 / 64), (1 / 2), (33 / 64), (7 / 32), (15 / 64)⟩ : Box) 2 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRLLLRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRLLLRRTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.split
      (Tree.witness (64 / 13) true)
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 13) true)
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 13) true)
              (Tree.split
                (Tree.witness (-115 / 192) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (64 / 13) true))))
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRLLLRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-53 / 128), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (33 / 64), (7 / 32), (15 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-53 / 128), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (33 / 64), (7 / 32), (15 / 64)⟩ : Box) 2 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRLLLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (33 / 64), (7 / 32), (15 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (33 / 64), (7 / 32), (15 / 64)⟩ : Box) 1 = (⟨(-23 / 128), (-11 / 64), (-27 / 64), (-53 / 128), (15 / 32), (31 / 64), (1 / 2), (33 / 64), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (33 / 64), (7 / 32), (15 / 64)⟩ : Box) 1 = (⟨(-23 / 128), (-11 / 64), (-53 / 128), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (33 / 64), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (33 / 64), (7 / 32), (15 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRLLLRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRLLLRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRLLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (33 / 64), (7 / 32), (15 / 64)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (33 / 64), (7 / 32), (15 / 64)⟩ : Box) 0 = (⟨(-3 / 16), (-23 / 128), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (33 / 64), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (33 / 64), (7 / 32), (15 / 64)⟩ : Box) 0 = (⟨(-23 / 128), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (33 / 64), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (33 / 64), (7 / 32), (15 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRLLLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRLLLR)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRLLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRLLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (33 / 64), (15 / 64), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (33 / 64), (15 / 64), (1 / 4)⟩ : Box) 0 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (33 / 64), (7 / 32), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (33 / 64), (7 / 32), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (33 / 64), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (33 / 64), (7 / 32), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (33 / 64), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (33 / 64), (7 / 32), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRLLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRLLR)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (64 / 13) true)
                (Tree.witness (-96 / 37) true)))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 13) true)
                  (Tree.split
                    (Tree.witness (31 / 192) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-192 / 73) true))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 73) true)
            (Tree.split
              (Tree.witness (-25 / 96) true)
              (Tree.split
                (Tree.witness (31 / 192) false)
                (Tree.witness (-96 / 37) true))))
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.split
      (Tree.witness (64 / 13) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 13) true)
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 13) true)
                (Tree.split
                  (Tree.witness (64 / 13) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (24 / 5) true)
                      (Tree.split
                        (Tree.witness (31 / 192) false)
                        (Tree.witness (64 / 13) true)))
                    (Tree.witness (64 / 13) true))))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (24 / 5) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 73) true)
                    (Tree.witness (64 / 13) true))
                  (Tree.witness (-192 / 73) true)))
              (Tree.witness (64 / 13) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 13) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (31 / 192) false)
                    (Tree.split
                      (Tree.witness (24 / 5) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (-192 / 73) true))
                        (Tree.witness (64 / 13) true))))
                  (Tree.witness (31 / 192) false)))
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (64 / 13) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (64 / 13) true))))))
          (Tree.split
            (Tree.witness (64 / 13) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true)))))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRLRLL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (33 / 64), (17 / 32), (7 / 32), (15 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (33 / 64), (17 / 32), (7 / 32), (15 / 64)⟩ : Box) 1 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRLRLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (31 / 192) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-96 / 37) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 73) true)
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true)))))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (64 / 13) true)
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 13) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (24 / 5) true)
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (64 / 13) true))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.witness (24 / 5) true)
                      (Tree.witness (15679283 / 100000000) false)))))
              (Tree.witness (64 / 13) true))
            (Tree.split
              (Tree.witness (31 / 192) false)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-115 / 192) true))))
          (Tree.split
            (Tree.witness (64 / 13) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (15679283 / 100000000) false)))))))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRLRLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (33 / 64), (17 / 32), (7 / 32), (15 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (33 / 64), (17 / 32), (7 / 32), (15 / 64)⟩ : Box) 1 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRLRL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (33 / 64), (17 / 32), (7 / 32), (15 / 64)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (33 / 64), (17 / 32), (7 / 32), (15 / 64)⟩ : Box) 0 = (⟨(-3 / 16), (-23 / 128), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (33 / 64), (17 / 32), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (33 / 64), (17 / 32), (7 / 32), (15 / 64)⟩ : Box) 0 = (⟨(-23 / 128), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (33 / 64), (17 / 32), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (33 / 64), (17 / 32), (7 / 32), (15 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRLRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRLRLR)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRLRRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRLRR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (33 / 64), (17 / 32), (15 / 64), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (33 / 64), (17 / 32), (15 / 64), (1 / 4)⟩ : Box) 0 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (33 / 64), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (33 / 64), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (33 / 64), (17 / 32), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (33 / 64), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (33 / 64), (17 / 32), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (33 / 64), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRLRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRLRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 3 = (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (33 / 64), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 3 = (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (33 / 64), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRLR)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-192 / 73) true)
    (Tree.split
      (Tree.split
        (Tree.witness (64 / 13) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 73) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 13) true)
                  (Tree.split
                    (Tree.witness (-115 / 192) true)
                    (Tree.witness (64 / 13) true)))
                (Tree.witness (-19 / 32) true))
              (Tree.witness (64 / 13) true)))
          (Tree.witness (64 / 13) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-115 / 192) true)
          (Tree.split
            (Tree.witness (-192 / 73) true)
            (Tree.split
              (Tree.witness (-96 / 37) true)
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.split
          (Tree.witness (-19 / 32) true)
          (Tree.split
            (Tree.witness (-96 / 37) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (64 / 13) true)
                (Tree.witness (-50000000 / 18699419) true))))))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRLLL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (1 / 2), (33 / 64), (7 / 32), (15 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (1 / 2), (33 / 64), (7 / 32), (15 / 64)⟩ : Box) 1 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRLLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 37) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-19 / 32) true)
                  (Tree.witness (-192 / 73) true))
                (Tree.witness (-29 / 48) true)))
            (Tree.split
              (Tree.witness (-96 / 37) true)
              (Tree.witness (-29 / 48) true)))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 73) true)
            (Tree.split
              (Tree.witness (-96 / 37) true)
              (Tree.witness (-115 / 192) true)))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.witness (-96 / 37) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-29 / 48) true)
          (Tree.witness (64 / 13) true))
        (Tree.split
          (Tree.witness (-19 / 32) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (64 / 13) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 73) true)
                      (Tree.witness (-115 / 192) true))
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.witness (24 / 5) true)
                (Tree.split
                  (Tree.witness (-113 / 192) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.witness (64 / 13) true)))))
      (Tree.split
        (Tree.witness (-115 / 192) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 37) true)
              (Tree.witness (-29 / 48) true))
            (Tree.witness (-29 / 48) true))))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRLLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (1 / 2), (33 / 64), (7 / 32), (15 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (1 / 2), (33 / 64), (7 / 32), (15 / 64)⟩ : Box) 1 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (1 / 2), (33 / 64), (7 / 32), (15 / 64)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (1 / 2), (33 / 64), (7 / 32), (15 / 64)⟩ : Box) 0 = (⟨(-3 / 16), (-23 / 128), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (1 / 2), (33 / 64), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (1 / 2), (33 / 64), (7 / 32), (15 / 64)⟩ : Box) 0 = (⟨(-23 / 128), (-11 / 64), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (1 / 2), (33 / 64), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (1 / 2), (33 / 64), (7 / 32), (15 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRLLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRLLR)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-53 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-13 / 48) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-115 / 192) true))))
            (Tree.witness (-1638027 / 6250000) true))))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (1 / 2), (33 / 64), (15 / 64), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (1 / 2), (33 / 64), (15 / 64), (1 / 4)⟩ : Box) 0 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (1 / 2), (33 / 64), (7 / 32), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (1 / 2), (33 / 64), (7 / 32), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (1 / 2), (33 / 64), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (1 / 2), (33 / 64), (7 / 32), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (1 / 2), (33 / 64), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (1 / 2), (33 / 64), (7 / 32), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRLR)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRRLLLTree : Tree :=
  (Tree.witness (-50000000 / 18699419) true)

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRRLLL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-27 / 64), (-53 / 128), (31 / 64), (1 / 2), (33 / 64), (17 / 32), (7 / 32), (15 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-27 / 64), (-53 / 128), (31 / 64), (1 / 2), (33 / 64), (17 / 32), (7 / 32), (15 / 64)⟩ : Box) 2 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRRLLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRRLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-96 / 37) true)
        (Tree.split
          (Tree.witness (64 / 13) true)
          (Tree.witness (-192 / 73) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 73) true)
              (Tree.witness (24 / 5) true))
            (Tree.witness (-192 / 73) true))
          (Tree.witness (-96 / 37) true))
        (Tree.split
          (Tree.witness (24 / 5) true)
          (Tree.witness (-115 / 192) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 73) true)
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (-96 / 37) true))
        (Tree.witness (64 / 13) true))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRRLLRLL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-53 / 128), (-13 / 32), (31 / 64), (63 / 128), (33 / 64), (67 / 128), (7 / 32), (15 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-53 / 128), (-13 / 32), (31 / 64), (63 / 128), (33 / 64), (67 / 128), (7 / 32), (15 / 64)⟩ : Box) 4 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRRLLRLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRRLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.split
            (Tree.witness (24 / 5) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 73) true)
                (Tree.split
                  (Tree.witness (-96 / 37) true)
                  (Tree.witness (24 / 5) true)))
              (Tree.witness (24 / 5) true)))
          (Tree.witness (-96 / 37) true)))
      (Tree.split
        (Tree.witness (-192 / 73) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-115 / 192) true)
              (Tree.witness (24 / 5) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 73) true)
                  (Tree.witness (64 / 13) true))
                (Tree.split
                  (Tree.witness (31 / 192) false)
                  (Tree.witness (24 / 5) true)))))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-192 / 73) true)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (-192 / 73) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 73) true)
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-192 / 73) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (-50000000 / 18699419) true))
        (Tree.split
          (Tree.witness (24 / 5) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 73) true)
                (Tree.split
                  (Tree.witness (-192 / 73) true)
                  (Tree.witness (64 / 13) true)))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 73) true)
                (Tree.split
                  (Tree.witness (-192 / 73) true)
                  (Tree.split
                    (Tree.witness (24 / 5) true)
                    (Tree.witness (-192 / 73) true))))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true)))))))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRRLLRLR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-53 / 128), (-13 / 32), (31 / 64), (63 / 128), (67 / 128), (17 / 32), (7 / 32), (15 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-53 / 128), (-13 / 32), (31 / 64), (63 / 128), (67 / 128), (17 / 32), (7 / 32), (15 / 64)⟩ : Box) 4 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRRLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRRLLRL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-53 / 128), (-13 / 32), (31 / 64), (63 / 128), (33 / 64), (17 / 32), (7 / 32), (15 / 64)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-53 / 128), (-13 / 32), (31 / 64), (63 / 128), (33 / 64), (17 / 32), (7 / 32), (15 / 64)⟩ : Box) 3 = (⟨(-3 / 16), (-23 / 128), (-53 / 128), (-13 / 32), (31 / 64), (63 / 128), (33 / 64), (67 / 128), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-53 / 128), (-13 / 32), (31 / 64), (63 / 128), (33 / 64), (17 / 32), (7 / 32), (15 / 64)⟩ : Box) 3 = (⟨(-3 / 16), (-23 / 128), (-53 / 128), (-13 / 32), (31 / 64), (63 / 128), (67 / 128), (17 / 32), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-53 / 128), (-13 / 32), (31 / 64), (63 / 128), (33 / 64), (17 / 32), (7 / 32), (15 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRRLLRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRRLLRLR)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRRLLRRTree : Tree :=
  (Tree.witness (-192 / 73) true)

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRRLLRR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-53 / 128), (-13 / 32), (63 / 128), (1 / 2), (33 / 64), (17 / 32), (7 / 32), (15 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-53 / 128), (-13 / 32), (63 / 128), (1 / 2), (33 / 64), (17 / 32), (7 / 32), (15 / 64)⟩ : Box) 3 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRRLLR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-53 / 128), (-13 / 32), (31 / 64), (1 / 2), (33 / 64), (17 / 32), (7 / 32), (15 / 64)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-53 / 128), (-13 / 32), (31 / 64), (1 / 2), (33 / 64), (17 / 32), (7 / 32), (15 / 64)⟩ : Box) 2 = (⟨(-3 / 16), (-23 / 128), (-53 / 128), (-13 / 32), (31 / 64), (63 / 128), (33 / 64), (17 / 32), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-53 / 128), (-13 / 32), (31 / 64), (1 / 2), (33 / 64), (17 / 32), (7 / 32), (15 / 64)⟩ : Box) 2 = (⟨(-3 / 16), (-23 / 128), (-53 / 128), (-13 / 32), (63 / 128), (1 / 2), (33 / 64), (17 / 32), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-53 / 128), (-13 / 32), (31 / 64), (1 / 2), (33 / 64), (17 / 32), (7 / 32), (15 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRRLLRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRRLLRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRRLL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (33 / 64), (17 / 32), (7 / 32), (15 / 64)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (33 / 64), (17 / 32), (7 / 32), (15 / 64)⟩ : Box) 1 = (⟨(-3 / 16), (-23 / 128), (-27 / 64), (-53 / 128), (31 / 64), (1 / 2), (33 / 64), (17 / 32), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (33 / 64), (17 / 32), (7 / 32), (15 / 64)⟩ : Box) 1 = (⟨(-3 / 16), (-23 / 128), (-53 / 128), (-13 / 32), (31 / 64), (1 / 2), (33 / 64), (17 / 32), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (33 / 64), (17 / 32), (7 / 32), (15 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRRLLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRRLLR)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 37) true)
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (-192 / 73) true)
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.witness (-192 / 73) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-50000000 / 18699419) true))))))
    (Tree.witness (-50000000 / 18699419) true))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRRLRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-27 / 64), (-53 / 128), (31 / 64), (1 / 2), (33 / 64), (17 / 32), (7 / 32), (15 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-27 / 64), (-53 / 128), (31 / 64), (1 / 2), (33 / 64), (17 / 32), (7 / 32), (15 / 64)⟩ : Box) 2 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRRLRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRRLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 73) true)
                  (Tree.witness (-115 / 192) true))
                (Tree.witness (-115 / 192) true)))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 73) true)
                  (Tree.split
                    (Tree.witness (64 / 13) true)
                    (Tree.witness (-29 / 48) true)))
                (Tree.split
                  (Tree.witness (-192 / 73) true)
                  (Tree.witness (-29 / 48) true)))))
          (Tree.witness (-29 / 48) true))
        (Tree.witness (-115 / 192) true))
      (Tree.witness (-29 / 48) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (24 / 5) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (24 / 5) true)))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 73) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-192 / 73) true)))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (64 / 13) true)
            (Tree.split
              (Tree.witness (-19 / 32) true)
              (Tree.witness (64 / 13) true)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (64 / 13) true))
                (Tree.witness (-19 / 32) true))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (64 / 13) true)
                    (Tree.witness (-115 / 192) true)))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-115 / 192) true)))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-29 / 48) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-115 / 192) true)
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.witness (24 / 5) true)
          (Tree.split
            (Tree.witness (-115 / 192) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (24 / 5) true)
                (Tree.witness (-29 / 48) true))))))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRRLRRLL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-53 / 128), (-13 / 32), (31 / 64), (63 / 128), (33 / 64), (67 / 128), (7 / 32), (15 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-53 / 128), (-13 / 32), (31 / 64), (63 / 128), (33 / 64), (67 / 128), (7 / 32), (15 / 64)⟩ : Box) 4 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRRLRRLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRRLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 37) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-192 / 73) true)))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-96 / 37) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (31 / 192) false)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRRLRRLRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-53 / 128), (-13 / 32), (31 / 64), (63 / 128), (67 / 128), (17 / 32), (7 / 32), (29 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-53 / 128), (-13 / 32), (31 / 64), (63 / 128), (67 / 128), (17 / 32), (7 / 32), (29 / 128)⟩ : Box) 0 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRRLRRLRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRRLRRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-192 / 73) true)))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-115 / 192) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (31 / 192) false)))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-192 / 73) true)))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.witness (-192 / 73) true))
    (Tree.split
      (Tree.split
        (Tree.witness (24 / 5) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (31 / 192) false)
                (Tree.split
                  (Tree.witness (24 / 5) true)
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 73) true)
              (Tree.witness (-115 / 192) true))
            (Tree.witness (-29 / 48) true))
          (Tree.split
            (Tree.witness (24 / 5) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 73) true)
              (Tree.split
                (Tree.witness (24 / 5) true)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (24 / 5) true))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (24 / 5) true)
                (Tree.split
                  (Tree.witness (24 / 5) true)
                  (Tree.split
                    (Tree.witness (-29 / 48) true)
                    (Tree.witness (-1638027 / 6250000) true))))))))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRRLRRLRRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-53 / 128), (-13 / 32), (31 / 64), (63 / 128), (67 / 128), (17 / 32), (29 / 128), (15 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-53 / 128), (-13 / 32), (31 / 64), (63 / 128), (67 / 128), (17 / 32), (29 / 128), (15 / 64)⟩ : Box) 1 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRRLRRLRRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRRLRRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 73) true)
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (31 / 192) false)
          (Tree.witness (24 / 5) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (15679283 / 100000000) false))))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-115 / 192) true))
              (Tree.witness (24 / 5) true))
            (Tree.witness (-115 / 192) true)))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.split
                (Tree.witness (24 / 5) true)
                (Tree.witness (-29 / 48) true)))
            (Tree.witness (15679283 / 100000000) false))))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRRLRRLRRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-53 / 128), (-13 / 32), (31 / 64), (63 / 128), (67 / 128), (17 / 32), (29 / 128), (15 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-53 / 128), (-13 / 32), (31 / 64), (63 / 128), (67 / 128), (17 / 32), (29 / 128), (15 / 64)⟩ : Box) 1 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRRLRRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRRLRRLRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-53 / 128), (-13 / 32), (31 / 64), (63 / 128), (67 / 128), (17 / 32), (29 / 128), (15 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-53 / 128), (-13 / 32), (31 / 64), (63 / 128), (67 / 128), (17 / 32), (29 / 128), (15 / 64)⟩ : Box) 0 = (⟨(-23 / 128), (-45 / 256), (-53 / 128), (-13 / 32), (31 / 64), (63 / 128), (67 / 128), (17 / 32), (29 / 128), (15 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-53 / 128), (-13 / 32), (31 / 64), (63 / 128), (67 / 128), (17 / 32), (29 / 128), (15 / 64)⟩ : Box) 0 = (⟨(-45 / 256), (-11 / 64), (-53 / 128), (-13 / 32), (31 / 64), (63 / 128), (67 / 128), (17 / 32), (29 / 128), (15 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-53 / 128), (-13 / 32), (31 / 64), (63 / 128), (67 / 128), (17 / 32), (29 / 128), (15 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRRLRRLRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRRLRRLRRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRRLRRLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-53 / 128), (-13 / 32), (31 / 64), (63 / 128), (67 / 128), (17 / 32), (7 / 32), (15 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-53 / 128), (-13 / 32), (31 / 64), (63 / 128), (67 / 128), (17 / 32), (7 / 32), (15 / 64)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-53 / 128), (-13 / 32), (31 / 64), (63 / 128), (67 / 128), (17 / 32), (7 / 32), (29 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-53 / 128), (-13 / 32), (31 / 64), (63 / 128), (67 / 128), (17 / 32), (7 / 32), (15 / 64)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-53 / 128), (-13 / 32), (31 / 64), (63 / 128), (67 / 128), (17 / 32), (29 / 128), (15 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-53 / 128), (-13 / 32), (31 / 64), (63 / 128), (67 / 128), (17 / 32), (7 / 32), (15 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRRLRRLRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRRLRRLRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRRLRRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-53 / 128), (-13 / 32), (31 / 64), (63 / 128), (33 / 64), (17 / 32), (7 / 32), (15 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-53 / 128), (-13 / 32), (31 / 64), (63 / 128), (33 / 64), (17 / 32), (7 / 32), (15 / 64)⟩ : Box) 3 = (⟨(-23 / 128), (-11 / 64), (-53 / 128), (-13 / 32), (31 / 64), (63 / 128), (33 / 64), (67 / 128), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-53 / 128), (-13 / 32), (31 / 64), (63 / 128), (33 / 64), (17 / 32), (7 / 32), (15 / 64)⟩ : Box) 3 = (⟨(-23 / 128), (-11 / 64), (-53 / 128), (-13 / 32), (31 / 64), (63 / 128), (67 / 128), (17 / 32), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-53 / 128), (-13 / 32), (31 / 64), (63 / 128), (33 / 64), (17 / 32), (7 / 32), (15 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRRLRRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRRLRRLR)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-115 / 192) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-192 / 73) true)
                  (Tree.witness (-29 / 48) true))))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.witness (-19 / 32) true)))
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-192 / 73) true)
                  (Tree.witness (-115 / 192) true)))
              (Tree.witness (-192 / 73) true))
            (Tree.witness (-50000000 / 18699419) true)))
        (Tree.split
          (Tree.witness (-192 / 73) true)
          (Tree.witness (-29 / 48) true)))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRRLRRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-53 / 128), (-13 / 32), (63 / 128), (1 / 2), (33 / 64), (17 / 32), (7 / 32), (15 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-53 / 128), (-13 / 32), (63 / 128), (1 / 2), (33 / 64), (17 / 32), (7 / 32), (15 / 64)⟩ : Box) 3 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRRLRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-53 / 128), (-13 / 32), (31 / 64), (1 / 2), (33 / 64), (17 / 32), (7 / 32), (15 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-53 / 128), (-13 / 32), (31 / 64), (1 / 2), (33 / 64), (17 / 32), (7 / 32), (15 / 64)⟩ : Box) 2 = (⟨(-23 / 128), (-11 / 64), (-53 / 128), (-13 / 32), (31 / 64), (63 / 128), (33 / 64), (17 / 32), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-53 / 128), (-13 / 32), (31 / 64), (1 / 2), (33 / 64), (17 / 32), (7 / 32), (15 / 64)⟩ : Box) 2 = (⟨(-23 / 128), (-11 / 64), (-53 / 128), (-13 / 32), (63 / 128), (1 / 2), (33 / 64), (17 / 32), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-53 / 128), (-13 / 32), (31 / 64), (1 / 2), (33 / 64), (17 / 32), (7 / 32), (15 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRRLRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRRLRRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRRLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (33 / 64), (17 / 32), (7 / 32), (15 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (33 / 64), (17 / 32), (7 / 32), (15 / 64)⟩ : Box) 1 = (⟨(-23 / 128), (-11 / 64), (-27 / 64), (-53 / 128), (31 / 64), (1 / 2), (33 / 64), (17 / 32), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (33 / 64), (17 / 32), (7 / 32), (15 / 64)⟩ : Box) 1 = (⟨(-23 / 128), (-11 / 64), (-53 / 128), (-13 / 32), (31 / 64), (1 / 2), (33 / 64), (17 / 32), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (33 / 64), (17 / 32), (7 / 32), (15 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRRLRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRRLRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRRL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (33 / 64), (17 / 32), (7 / 32), (15 / 64)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (33 / 64), (17 / 32), (7 / 32), (15 / 64)⟩ : Box) 0 = (⟨(-3 / 16), (-23 / 128), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (33 / 64), (17 / 32), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (33 / 64), (17 / 32), (7 / 32), (15 / 64)⟩ : Box) 0 = (⟨(-23 / 128), (-11 / 64), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (33 / 64), (17 / 32), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (33 / 64), (17 / 32), (7 / 32), (15 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRRLR)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRRRTree : Tree :=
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
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-192 / 73) true)))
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
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-50000000 / 18699419) true)))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-29 / 48) true)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.split
                      (Tree.witness (-115 / 192) true)
                      (Tree.witness (-1638027 / 6250000) true))))))
            (Tree.witness (-1638027 / 6250000) true))))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRRR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (33 / 64), (17 / 32), (15 / 64), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (33 / 64), (17 / 32), (15 / 64), (1 / 4)⟩ : Box) 0 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (33 / 64), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (33 / 64), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (33 / 64), (17 / 32), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (33 / 64), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (33 / 64), (17 / 32), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (33 / 64), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 3 = (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (1 / 2), (33 / 64), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 3 = (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (33 / 64), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 2 = (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 2 = (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 1 = (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-27 / 64), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 1 = (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRLR)

public theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRL_checked : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) := cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRL
private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (32 / 7) true))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (32 / 7) true))
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (32 / 7) true)))
                (Tree.witness (-1638027 / 6250000) true))))))
      (Tree.witness (-1638027 / 6250000) true))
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
                  (Tree.witness (-17 / 64) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (7 / 48) false)
                          (Tree.witness (-1638027 / 6250000) true))
                        (Tree.witness (7 / 48) false)))))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-17 / 64) true)))))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-13 / 48) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.witness (-64 / 49) false))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (-13 / 48) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.witness (-13 / 48) true)))
              (Tree.witness (32 / 7) true)))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (32 / 7) true))
            (Tree.split
              (Tree.witness (-13 / 48) true)
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-64 / 49) false)
                        (Tree.witness (32 / 7) true))
                      (Tree.witness (-119 / 192) true))
                    (Tree.witness (-13 / 48) true))))))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 49) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-5 / 8) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-119 / 192) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-64 / 49) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-119 / 192) true)
                  (Tree.split
                    (Tree.witness (-5 / 8) true)
                    (Tree.witness (32 / 7) true)))
                (Tree.witness (-5 / 8) true))))
          (Tree.witness (-13 / 48) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 49) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-64 / 49) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-64 / 49) false))
                (Tree.witness (-48 / 37) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-5 / 8) true)
                    (Tree.split
                      (Tree.witness (-64 / 49) false)
                      (Tree.witness (-119 / 192) true)))
                  (Tree.split
                    (Tree.witness (-5 / 8) true)
                    (Tree.split
                      (Tree.witness (-64 / 49) false)
                      (Tree.split
                        (Tree.witness (-13 / 48) true)
                        (Tree.witness (-5 / 8) true)))))
                (Tree.witness (-5 / 8) true))))
          (Tree.witness (-13 / 48) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLLRLLL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (5 / 8), (81 / 128), (19 / 64), (39 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (5 / 8), (81 / 128), (19 / 64), (39 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLLRLLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-13 / 48) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-13 / 48) true)
              (Tree.witness (-119 / 192) true)))
          (Tree.split
            (Tree.witness (-13 / 48) true)
            (Tree.witness (-119 / 192) true)))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-13 / 48) true)
              (Tree.witness (-64 / 49) false)))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-13 / 48) true)
              (Tree.witness (-5 / 8) true))))
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLLRLLRL : Exterior false true false (⟨(-43 / 256), (-21 / 128), (-23 / 64), (-91 / 256), (69 / 128), (35 / 64), (5 / 8), (81 / 128), (19 / 64), (39 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-43 / 256), (-21 / 128), (-23 / 64), (-91 / 256), (69 / 128), (35 / 64), (5 / 8), (81 / 128), (19 / 64), (39 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLLRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLLRLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-13 / 48) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-5 / 8) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-119 / 192) true)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.witness (32 / 7) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-5 / 8) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-5 / 8) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-119 / 192) true))
          (Tree.witness (-119 / 192) true)))
      (Tree.witness (-1638027 / 6250000) true))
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
                    (Tree.witness (-5 / 8) true))
                  (Tree.witness (-5 / 8) true))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-17 / 64) true)
                  (Tree.witness (-119 / 192) true))
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-5 / 8) true)
                (Tree.witness (32 / 7) true))
              (Tree.split
                (Tree.witness (-5 / 8) true)
                (Tree.witness (-13 / 48) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (-13 / 48) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-121 / 192) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-5 / 8) true)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.split
                (Tree.witness (-5 / 8) true)
                (Tree.witness (-13 / 48) true)))
            (Tree.witness (-5 / 8) true))))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLLRLLRRL : Exterior false true false (⟨(-43 / 256), (-21 / 128), (-91 / 256), (-45 / 128), (69 / 128), (139 / 256), (5 / 8), (81 / 128), (19 / 64), (39 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-43 / 256), (-21 / 128), (-91 / 256), (-45 / 128), (69 / 128), (139 / 256), (5 / 8), (81 / 128), (19 / 64), (39 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLLRLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLLRLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-119 / 192) true)
      (Tree.split
        (Tree.witness (-13 / 48) true)
        (Tree.split
          (Tree.witness (-53 / 192) true)
          (Tree.split
            (Tree.witness (-13 / 48) true)
            (Tree.witness (-5 / 8) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-5 / 8) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-5 / 8) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-5 / 8) true))
          (Tree.witness (-5 / 8) true))
        (Tree.witness (-5 / 8) true))
      (Tree.split
        (Tree.witness (-13 / 48) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-13 / 48) true)
            (Tree.witness (-119 / 192) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLLRLLRRR : Exterior false true false (⟨(-43 / 256), (-21 / 128), (-91 / 256), (-45 / 128), (139 / 256), (35 / 64), (5 / 8), (81 / 128), (19 / 64), (39 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-43 / 256), (-21 / 128), (-91 / 256), (-45 / 128), (139 / 256), (35 / 64), (5 / 8), (81 / 128), (19 / 64), (39 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLLRLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLLRLLRR : Exterior false true false (⟨(-43 / 256), (-21 / 128), (-91 / 256), (-45 / 128), (69 / 128), (35 / 64), (5 / 8), (81 / 128), (19 / 64), (39 / 128)⟩ : Box) := by
  have hl : left (⟨(-43 / 256), (-21 / 128), (-91 / 256), (-45 / 128), (69 / 128), (35 / 64), (5 / 8), (81 / 128), (19 / 64), (39 / 128)⟩ : Box) 2 = (⟨(-43 / 256), (-21 / 128), (-91 / 256), (-45 / 128), (69 / 128), (139 / 256), (5 / 8), (81 / 128), (19 / 64), (39 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-43 / 256), (-21 / 128), (-91 / 256), (-45 / 128), (69 / 128), (35 / 64), (5 / 8), (81 / 128), (19 / 64), (39 / 128)⟩ : Box) 2 = (⟨(-43 / 256), (-21 / 128), (-91 / 256), (-45 / 128), (139 / 256), (35 / 64), (5 / 8), (81 / 128), (19 / 64), (39 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-43 / 256), (-21 / 128), (-91 / 256), (-45 / 128), (69 / 128), (35 / 64), (5 / 8), (81 / 128), (19 / 64), (39 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLLRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLLRLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLLRLLR : Exterior false true false (⟨(-43 / 256), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (5 / 8), (81 / 128), (19 / 64), (39 / 128)⟩ : Box) := by
  have hl : left (⟨(-43 / 256), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (5 / 8), (81 / 128), (19 / 64), (39 / 128)⟩ : Box) 1 = (⟨(-43 / 256), (-21 / 128), (-23 / 64), (-91 / 256), (69 / 128), (35 / 64), (5 / 8), (81 / 128), (19 / 64), (39 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-43 / 256), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (5 / 8), (81 / 128), (19 / 64), (39 / 128)⟩ : Box) 1 = (⟨(-43 / 256), (-21 / 128), (-91 / 256), (-45 / 128), (69 / 128), (35 / 64), (5 / 8), (81 / 128), (19 / 64), (39 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-43 / 256), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (5 / 8), (81 / 128), (19 / 64), (39 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLLRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLLRLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (5 / 8), (81 / 128), (19 / 64), (39 / 128)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (5 / 8), (81 / 128), (19 / 64), (39 / 128)⟩ : Box) 0 = (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (5 / 8), (81 / 128), (19 / 64), (39 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (5 / 8), (81 / 128), (19 / 64), (39 / 128)⟩ : Box) 0 = (⟨(-43 / 256), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (5 / 8), (81 / 128), (19 / 64), (39 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (5 / 8), (81 / 128), (19 / 64), (39 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLLRLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLLRLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLLRLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (5 / 8), (81 / 128), (39 / 128), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (5 / 8), (81 / 128), (39 / 128), (5 / 16)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLLRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (5 / 8), (81 / 128), (19 / 64), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (5 / 8), (81 / 128), (19 / 64), (5 / 16)⟩ : Box) 4 = (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (5 / 8), (81 / 128), (19 / 64), (39 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (5 / 8), (81 / 128), (19 / 64), (5 / 16)⟩ : Box) 4 = (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (5 / 8), (81 / 128), (39 / 128), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (5 / 8), (81 / 128), (19 / 64), (5 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLLRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLLRRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-13 / 48) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-64 / 49) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-64 / 49) false))))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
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
                    (Tree.split
                      (Tree.witness (-64 / 49) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-17 / 64) true)
                          (Tree.witness (-5 / 8) true))
                        (Tree.witness (-5 / 8) true)))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-64 / 49) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-17 / 64) true)
                          (Tree.witness (-64 / 49) false))
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-119 / 192) true)
                            (Tree.split
                              (Tree.witness (-5 / 8) true)
                              (Tree.witness (-1638027 / 6250000) true)))
                          (Tree.witness (-5 / 8) true))))
                    (Tree.witness (-1638027 / 6250000) true))))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-64 / 49) false)))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-64 / 49) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-64 / 49) false)
                    (Tree.witness (-1638027 / 6250000) true))))))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 49) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (-64 / 49) false)
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLLRRLL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLLRRLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-17 / 64) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-13 / 48) true)
              (Tree.witness (-119 / 192) true))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-13 / 48) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-64 / 49) false))))
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLLRRLRL : Exterior false true false (⟨(-43 / 256), (-21 / 128), (-23 / 64), (-91 / 256), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-43 / 256), (-21 / 128), (-23 / 64), (-91 / 256), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLLRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLLRRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-17 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-13 / 48) true)
                    (Tree.witness (32 / 7) true))
                  (Tree.split
                    (Tree.witness (-17 / 64) true)
                    (Tree.witness (-5 / 8) true)))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-17 / 64) true)
                      (Tree.split
                        (Tree.witness (-119 / 192) true)
                        (Tree.witness (29 / 192) false))))
                  (Tree.witness (7 / 48) false))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-5 / 8) true)
                (Tree.witness (-13 / 48) true))
              (Tree.split
                (Tree.witness (-119 / 192) true)
                (Tree.witness (-13 / 48) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-5 / 8) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-5 / 8) true)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-5 / 8) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (29 / 192) false))
            (Tree.split
              (Tree.witness (-5 / 8) true)
              (Tree.split
                (Tree.witness (-121 / 192) true)
                (Tree.split
                  (Tree.witness (-17 / 64) true)
                  (Tree.witness (-5 / 8) true)))))))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (7 / 48) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (7 / 48) false))
            (Tree.split
              (Tree.split
                (Tree.witness (29 / 192) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (7 / 48) false)
                (Tree.witness (-1638027 / 6250000) true)))))
        (Tree.witness (7 / 48) false))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLLRRLRRL : Exterior false true false (⟨(-43 / 256), (-21 / 128), (-91 / 256), (-45 / 128), (69 / 128), (139 / 256), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-43 / 256), (-21 / 128), (-91 / 256), (-45 / 128), (69 / 128), (139 / 256), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLLRRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLLRRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-5 / 8) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-119 / 192) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-64 / 49) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-119 / 192) true)
              (Tree.split
                (Tree.witness (-121 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-5 / 8) true))
                  (Tree.witness (-5 / 8) true))))
            (Tree.witness (-121 / 192) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-5 / 8) true)
              (Tree.split
                (Tree.witness (-121 / 192) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-121 / 192) true))
          (Tree.witness (-121 / 192) true)))
      (Tree.split
        (Tree.witness (-13 / 48) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-121 / 192) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-13 / 48) true))))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 49) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (7 / 48) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-64 / 49) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-121 / 192) true)
                (Tree.split
                  (Tree.witness (-64 / 49) false)
                  (Tree.witness (-119 / 192) true)))
              (Tree.split
                (Tree.witness (-5 / 8) true)
                (Tree.split
                  (Tree.witness (-17 / 64) true)
                  (Tree.witness (29 / 192) false))))
            (Tree.witness (-5 / 8) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (29 / 192) false)
            (Tree.witness (-5 / 8) true))
          (Tree.witness (-5 / 8) true)))
      (Tree.witness (-13 / 48) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLLRRLRRR : Exterior false true false (⟨(-43 / 256), (-21 / 128), (-91 / 256), (-45 / 128), (139 / 256), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-43 / 256), (-21 / 128), (-91 / 256), (-45 / 128), (139 / 256), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLLRRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLLRRLRR : Exterior false true false (⟨(-43 / 256), (-21 / 128), (-91 / 256), (-45 / 128), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) := by
  have hl : left (⟨(-43 / 256), (-21 / 128), (-91 / 256), (-45 / 128), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) 2 = (⟨(-43 / 256), (-21 / 128), (-91 / 256), (-45 / 128), (69 / 128), (139 / 256), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-43 / 256), (-21 / 128), (-91 / 256), (-45 / 128), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) 2 = (⟨(-43 / 256), (-21 / 128), (-91 / 256), (-45 / 128), (139 / 256), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-43 / 256), (-21 / 128), (-91 / 256), (-45 / 128), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLLRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLLRRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLLRRLR : Exterior false true false (⟨(-43 / 256), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) := by
  have hl : left (⟨(-43 / 256), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) 1 = (⟨(-43 / 256), (-21 / 128), (-23 / 64), (-91 / 256), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-43 / 256), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) 1 = (⟨(-43 / 256), (-21 / 128), (-91 / 256), (-45 / 128), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-43 / 256), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLLRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLLRRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) 0 = (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) 0 = (⟨(-43 / 256), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLLRRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLLRRRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLLRRR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (39 / 128), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (39 / 128), (5 / 16)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLLRR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 4 = (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 4 = (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (39 / 128), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 3 = (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (5 / 8), (81 / 128), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 3 = (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 2 = (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 2 = (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLRLTree : Tree :=
  (Tree.split
    (Tree.witness (32 / 7) true)
    (Tree.split
      (Tree.split
        (Tree.witness (32 / 7) true)
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (29 / 192) false)
                    (Tree.witness (32 / 7) true))
                  (Tree.witness (7 / 48) false))
                (Tree.witness (-13 / 48) true))))
          (Tree.witness (192 / 41) true)))
      (Tree.witness (-13 / 48) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (17 / 32), (69 / 128), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (17 / 32), (69 / 128), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 49) false)
                (Tree.witness (-119 / 192) true))
              (Tree.witness (32 / 7) true))))
        (Tree.witness (192 / 41) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.witness (-5 / 8) true))
              (Tree.witness (32 / 7) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (32 / 7) true))
            (Tree.split
              (Tree.witness (-121 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.split
                      (Tree.witness (-119 / 192) true)
                      (Tree.split
                        (Tree.witness (-121 / 192) true)
                        (Tree.witness (-13 / 48) true))))
                  (Tree.witness (32 / 7) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.witness (-121 / 192) true))
                  (Tree.witness (-121 / 192) true))))))
        (Tree.witness (32 / 7) true)))
    (Tree.witness (32 / 7) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLRRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (5 / 8), (81 / 128), (19 / 64), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (5 / 8), (81 / 128), (19 / 64), (5 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLRRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (32 / 7) true)
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 49) false)
                  (Tree.witness (-5 / 8) true))
                (Tree.witness (32 / 7) true))))
          (Tree.witness (32 / 7) true)))
      (Tree.witness (32 / 7) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.witness (-64 / 49) false))
          (Tree.witness (32 / 7) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (29 / 192) false)
                    (Tree.witness (32 / 7) true))
                  (Tree.witness (7 / 48) false))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 49) false)
                  (Tree.witness (-5 / 8) true))
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.split
                    (Tree.witness (-17 / 64) true)
                    (Tree.witness (32 / 7) true))))
              (Tree.split
                (Tree.witness (-64 / 49) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (32 / 7) true))
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (32 / 7) true)
                      (Tree.witness (-96 / 73) false)))))))
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.split
                (Tree.witness (-5 / 8) true)
                (Tree.witness (32 / 7) true))))))
      (Tree.split
        (Tree.witness (32 / 7) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (32 / 7) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLRRRLLLL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-45 / 128), (-89 / 256), (69 / 128), (139 / 256), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-45 / 128), (-89 / 256), (69 / 128), (139 / 256), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLRRRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLRRRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-64 / 49) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-121 / 192) true)
                (Tree.witness (32 / 7) true))
              (Tree.witness (-64 / 49) false))
            (Tree.witness (-5 / 8) true))
          (Tree.witness (-5 / 8) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-13 / 48) true)
            (Tree.witness (-64 / 49) false))
          (Tree.witness (32 / 7) true))
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 49) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-64 / 49) false)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.witness (32 / 7) true))))
    (Tree.split
      (Tree.witness (-64 / 49) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-64 / 49) false))
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.witness (-64 / 49) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (-13 / 48) true)
            (Tree.witness (-64 / 49) false))
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-119 / 192) true)
                (Tree.witness (32 / 7) true))
              (Tree.witness (-64 / 49) false)))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLRRRLLLR : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-45 / 128), (-89 / 256), (139 / 256), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-45 / 128), (-89 / 256), (139 / 256), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLRRRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLRRRLLL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-45 / 128), (-89 / 256), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-43 / 256), (-45 / 128), (-89 / 256), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) 2 = (⟨(-11 / 64), (-43 / 256), (-45 / 128), (-89 / 256), (69 / 128), (139 / 256), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-43 / 256), (-45 / 128), (-89 / 256), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) 2 = (⟨(-11 / 64), (-43 / 256), (-45 / 128), (-89 / 256), (139 / 256), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-43 / 256), (-45 / 128), (-89 / 256), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLRRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLRRRLLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLRRRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (32 / 7) true)
    (Tree.split
      (Tree.witness (32 / 7) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 49) false)
          (Tree.witness (-121 / 192) true))
        (Tree.witness (32 / 7) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLRRRLLR : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-89 / 256), (-11 / 32), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-89 / 256), (-11 / 32), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLRRRLL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-43 / 256), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) 1 = (⟨(-11 / 64), (-43 / 256), (-45 / 128), (-89 / 256), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-43 / 256), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) 1 = (⟨(-11 / 64), (-43 / 256), (-89 / 256), (-11 / 32), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-43 / 256), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLRRRLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLRRRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.witness (-119 / 192) true)
              (Tree.split
                (Tree.witness (-121 / 192) true)
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.witness (-5 / 8) true)))))
          (Tree.witness (32 / 7) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-119 / 192) true)
              (Tree.split
                (Tree.witness (-121 / 192) true)
                (Tree.witness (32 / 7) true)))
            (Tree.witness (-121 / 192) true))
          (Tree.witness (-121 / 192) true)))
      (Tree.split
        (Tree.witness (32 / 7) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.witness (-17 / 64) true)))
          (Tree.witness (32 / 7) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (7 / 48) false)
                (Tree.witness (32 / 7) true))
              (Tree.witness (7 / 48) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-121 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-13 / 48) true)
                      (Tree.split
                        (Tree.witness (-119 / 192) true)
                        (Tree.witness (-17 / 64) true)))
                    (Tree.witness (32 / 7) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-17 / 64) true)
                      (Tree.witness (-5 / 8) true))
                    (Tree.witness (-5 / 8) true))))
              (Tree.split
                (Tree.witness (-5 / 8) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-17 / 64) true)
                    (Tree.split
                      (Tree.witness (29 / 192) false)
                      (Tree.witness (-5 / 8) true)))
                  (Tree.witness (7 / 48) false)))))
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.witness (-5 / 8) true)))
        (Tree.split
          (Tree.witness (29 / 192) false)
          (Tree.witness (-5 / 8) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (32 / 7) true))
        (Tree.split
          (Tree.witness (-13 / 48) true)
          (Tree.witness (32 / 7) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLRRRLRLL : Exterior false true false (⟨(-43 / 256), (-21 / 128), (-45 / 128), (-89 / 256), (69 / 128), (139 / 256), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-43 / 256), (-21 / 128), (-45 / 128), (-89 / 256), (69 / 128), (139 / 256), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLRRRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLRRRLRLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-5 / 8) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (32 / 7) true))
                (Tree.witness (-119 / 192) true))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-5 / 8) true)
              (Tree.witness (-13 / 48) true))
            (Tree.split
              (Tree.witness (-5 / 8) true)
              (Tree.witness (-13 / 48) true))))
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.witness (-5 / 8) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-121 / 192) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-5 / 8) true)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-5 / 8) true))
        (Tree.witness (-5 / 8) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLRRRLRLRL : Exterior false true false (⟨(-43 / 256), (-21 / 128), (-45 / 128), (-89 / 256), (139 / 256), (35 / 64), (81 / 128), (163 / 256), (19 / 64), (39 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-43 / 256), (-21 / 128), (-45 / 128), (-89 / 256), (139 / 256), (35 / 64), (81 / 128), (163 / 256), (19 / 64), (39 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLRRRLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLRRRLRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (-5 / 8) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-5 / 8) true)))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-17 / 64) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-5 / 8) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-64 / 49) false)
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.witness (-5 / 8) true))
                  (Tree.witness (-5 / 8) true))
                (Tree.witness (-5 / 8) true))
              (Tree.witness (-13 / 48) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-121 / 192) true)
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.witness (-5 / 8) true)))
            (Tree.split
              (Tree.witness (-121 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.witness (-5 / 8) true))
                (Tree.witness (-5 / 8) true))))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-5 / 8) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-119 / 192) true)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.witness (-119 / 192) true)
            (Tree.split
              (Tree.witness (-121 / 192) true)
              (Tree.witness (-13 / 48) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (-119 / 192) true)
            (Tree.split
              (Tree.witness (-121 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-5 / 8) true))
                (Tree.witness (-5 / 8) true))))
          (Tree.witness (-121 / 192) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLRRRLRLRR : Exterior false true false (⟨(-43 / 256), (-21 / 128), (-45 / 128), (-89 / 256), (139 / 256), (35 / 64), (163 / 256), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-43 / 256), (-21 / 128), (-45 / 128), (-89 / 256), (139 / 256), (35 / 64), (163 / 256), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLRRRLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLRRRLRLR : Exterior false true false (⟨(-43 / 256), (-21 / 128), (-45 / 128), (-89 / 256), (139 / 256), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) := by
  have hl : left (⟨(-43 / 256), (-21 / 128), (-45 / 128), (-89 / 256), (139 / 256), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) 3 = (⟨(-43 / 256), (-21 / 128), (-45 / 128), (-89 / 256), (139 / 256), (35 / 64), (81 / 128), (163 / 256), (19 / 64), (39 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-43 / 256), (-21 / 128), (-45 / 128), (-89 / 256), (139 / 256), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) 3 = (⟨(-43 / 256), (-21 / 128), (-45 / 128), (-89 / 256), (139 / 256), (35 / 64), (163 / 256), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-43 / 256), (-21 / 128), (-45 / 128), (-89 / 256), (139 / 256), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLRRRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLRRRLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLRRRLRL : Exterior false true false (⟨(-43 / 256), (-21 / 128), (-45 / 128), (-89 / 256), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) := by
  have hl : left (⟨(-43 / 256), (-21 / 128), (-45 / 128), (-89 / 256), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) 2 = (⟨(-43 / 256), (-21 / 128), (-45 / 128), (-89 / 256), (69 / 128), (139 / 256), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-43 / 256), (-21 / 128), (-45 / 128), (-89 / 256), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) 2 = (⟨(-43 / 256), (-21 / 128), (-45 / 128), (-89 / 256), (139 / 256), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-43 / 256), (-21 / 128), (-45 / 128), (-89 / 256), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLRRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLRRRLRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLRRRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (32 / 7) true)
    (Tree.split
      (Tree.witness (-119 / 192) true)
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.witness (-121 / 192) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLRRRLRR : Exterior false true false (⟨(-43 / 256), (-21 / 128), (-89 / 256), (-11 / 32), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-43 / 256), (-21 / 128), (-89 / 256), (-11 / 32), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLRRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLRRRLR : Exterior false true false (⟨(-43 / 256), (-21 / 128), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) := by
  have hl : left (⟨(-43 / 256), (-21 / 128), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) 1 = (⟨(-43 / 256), (-21 / 128), (-45 / 128), (-89 / 256), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-43 / 256), (-21 / 128), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) 1 = (⟨(-43 / 256), (-21 / 128), (-89 / 256), (-11 / 32), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-43 / 256), (-21 / 128), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLRRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLRRRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) 0 = (⟨(-11 / 64), (-43 / 256), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) 0 = (⟨(-43 / 256), (-21 / 128), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLRRRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.witness (32 / 7) true))
    (Tree.split
      (Tree.witness (-13 / 48) true)
      (Tree.witness (32 / 7) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLRRRR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (39 / 128), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (39 / 128), (5 / 16)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLRRR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 4 = (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 4 = (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (39 / 128), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLRR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 3 = (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (5 / 8), (81 / 128), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 3 = (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 2 = (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (17 / 32), (69 / 128), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 2 = (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 1 = (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 1 = (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRLR)

public theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRL_checked : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRL

end CFM.Six.PhaseCover
