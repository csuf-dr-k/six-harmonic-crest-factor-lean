module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover3RLRRRLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-163 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (5 / 48) false)
                  (Tree.witness (-77 / 96) true))
                (Tree.witness (-157 / 192) true))
              (Tree.witness (-157 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (131 / 192) false)
                  (Tree.split
                    (Tree.witness (-85 / 96) true)
                    (Tree.witness (31 / 48) false)))
                (Tree.split
                  (Tree.witness (7 / 96) false)
                  (Tree.witness (-169 / 192) true)))
              (Tree.witness (7 / 96) false))))
        (Tree.split
          (Tree.witness (-43 / 48) true)
          (Tree.split
            (Tree.witness (-53 / 64) true)
            (Tree.witness (-167 / 192) true))))
      (Tree.witness (-163 / 192) true))
    (Tree.witness (-163 / 192) true))

private theorem cover3RLRRRLRLLL : Exterior true false false (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 cover3RLRRRLRLLLTree (by decide +kernel)

private def cover3RLRRRLRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 121) false)
            (Tree.witness (-181 / 192) true))
          (Tree.witness (-192 / 115) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-173 / 192) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 59) false)
                  (Tree.witness (121 / 192) false))
                (Tree.split
                  (Tree.witness (-181 / 192) true)
                  (Tree.split
                    (Tree.witness (-57 / 64) true)
                    (Tree.witness (-192 / 113) false)))))
            (Tree.split
              (Tree.split
                (Tree.witness (11 / 192) false)
                (Tree.split
                  (Tree.witness (-61 / 64) true)
                  (Tree.split
                    (Tree.witness (-11 / 12) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-91 / 96) true)))))
              (Tree.split
                (Tree.witness (7 / 192) false)
                (Tree.witness (-61 / 64) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-96 / 55) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-19 / 64) true)
                (Tree.split
                  (Tree.witness (-31 / 32) true)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-15 / 16) true)
                  (Tree.witness (1 / 48) false))
                (Tree.witness (-185 / 192) true))))))
      (Tree.split
        (Tree.witness (-187 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1 / 4) true)
              (Tree.witness (-181 / 192) true))
            (Tree.witness (-23 / 24) true))
          (Tree.split
            (Tree.witness (-192 / 107) false)
            (Tree.witness (-47 / 48) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-23 / 24) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-15 / 16) true)
                  (Tree.witness (1 / 24) false))
                (Tree.witness (-181 / 192) true))
              (Tree.witness (-181 / 192) true))
            (Tree.witness (-91 / 96) true))
          (Tree.split
            (Tree.witness (-192 / 115) false)
            (Tree.witness (-91 / 96) true))))
      (Tree.witness (-47 / 48) true)))

private theorem cover3RLRRRLRLLRL : Exterior true false false (⟨(0), (1 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound true false false (⟨(0), (1 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 1 cover3RLRRRLRLLRLTree (by decide +kernel)

private def cover3RLRRRLRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-187 / 192) true)
        (Tree.split
          (Tree.witness (5 / 96) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (7 / 192) false)
                (Tree.witness (-63 / 64) true))
              (Tree.witness (-61 / 64) true))
            (Tree.witness (-23 / 24) true))))
      (Tree.witness (-191 / 192) true))
    (Tree.witness (-47 / 48) true))

private theorem cover3RLRRRLRLLRR : Exterior true false false (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound true false false (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 1 cover3RLRRRLRLLRRTree (by decide +kernel)


private theorem cover3RLRRRLRLLR : Exterior true false false (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 0 = (⟨(0), (1 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 0 (hl.symm ▸ cover3RLRRRLRLLRL) (hr.symm ▸ cover3RLRRRLRLLRR)


private theorem cover3RLRRRLRLL : Exterior true false false (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover3RLRRRLRLLL) (hr.symm ▸ cover3RLRRRLRLLR)

private def cover3RLRRRLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (43 / 64) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (3 / 32) false)
                  (Tree.split
                    (Tree.witness (-13 / 16) true)
                    (Tree.witness (65 / 96) false)))
                (Tree.witness (-77 / 96) true)))
            (Tree.witness (2 / 3) false))
          (Tree.witness (127 / 192) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (133 / 192) false)
                  (Tree.witness (64 / 23) false))
                (Tree.witness (-77 / 96) true))
              (Tree.witness (-77 / 96) true))
            (Tree.split
              (Tree.split
                (Tree.witness (2 / 3) false)
                (Tree.split
                  (Tree.witness (41 / 64) false)
                  (Tree.split
                    (Tree.witness (-43 / 48) true)
                    (Tree.witness (61 / 96) false))))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-169 / 192) true)
                    (Tree.witness (61 / 96) false))
                  (Tree.split
                    (Tree.witness (-175 / 192) true)
                    (Tree.split
                      (Tree.witness (-55 / 64) true)
                      (Tree.split
                        (Tree.witness (39 / 64) false)
                        (Tree.witness (-11 / 12) true)))))
                (Tree.witness (-85 / 96) true))))
          (Tree.split
            (Tree.witness (48 / 17) false)
            (Tree.witness (21 / 32) false))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-77 / 96) true)
            (Tree.witness (43 / 64) false))
          (Tree.witness (2 / 3) false))
        (Tree.split
          (Tree.witness (-27 / 32) true)
          (Tree.split
            (Tree.witness (-13 / 16) true)
            (Tree.split
              (Tree.witness (119 / 192) false)
              (Tree.witness (-169 / 192) true))))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (5 / 64) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (131 / 192) false)
                  (Tree.witness (-49 / 64) true))
                (Tree.witness (-77 / 96) true))
              (Tree.witness (-49 / 64) true))
            (Tree.witness (11 / 192) false)))
        (Tree.split
          (Tree.witness (-27 / 32) true)
          (Tree.split
            (Tree.witness (-77 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (13 / 192) false)
                    (Tree.witness (5 / 8) false))
                  (Tree.witness (48 / 17) false))
                (Tree.witness (-7 / 8) true))
              (Tree.witness (-83 / 96) true)))))
      (Tree.witness (-5 / 6) true)))

private theorem cover3RLRRRLRLRL : Exterior true false false (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 0 cover3RLRRRLRLRLTree (by decide +kernel)

private def cover3RLRRRLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (39 / 64) false)
            (Tree.split
              (Tree.witness (119 / 192) false)
              (Tree.witness (7 / 192) false)))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-17 / 48) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (1 / 24) false)
                    (Tree.witness (-11 / 32) true))
                  (Tree.witness (-11 / 32) true))))))
        (Tree.witness (19 / 32) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (39 / 64) false)
                (Tree.split
                  (Tree.witness (-15 / 16) true)
                  (Tree.witness (113 / 192) false))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-175 / 192) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (113 / 192) false))
                (Tree.split
                  (Tree.witness (-23 / 24) true)
                  (Tree.witness (39 / 64) false)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-61 / 64) true)
                  (Tree.witness (39 / 64) false))
                (Tree.witness (-61 / 64) true))))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-47 / 48) true)
                  (Tree.witness (-61 / 192) true))
                (Tree.witness (-47 / 48) true)))))
        (Tree.witness (19 / 32) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (59 / 96) false)
            (Tree.witness (5 / 192) false))
          (Tree.split
            (Tree.witness (59 / 96) false)
            (Tree.witness (1 / 48) false)))
        (Tree.witness (29 / 48) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (59 / 96) false)
                (Tree.witness (-181 / 192) true))
              (Tree.witness (-23 / 24) true))
            (Tree.witness (-185 / 192) true))
          (Tree.split
            (Tree.witness (-64 / 35) false)
            (Tree.witness (-63 / 64) true)))
        (Tree.split
          (Tree.witness (59 / 96) false)
          (Tree.witness (113 / 192) false)))))

private theorem cover3RLRRRLRLRRL : Exterior true false false (⟨(0), (1 / 4), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) :=
  check_sound true false false (⟨(0), (1 / 4), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 1 cover3RLRRRLRLRRLTree (by decide +kernel)

private def cover3RLRRRLRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (5 / 192) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-89 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-191 / 192) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1 / 3) true)
                      (Tree.witness (-47 / 48) true))
                    (Tree.witness (-65 / 192) true)))
                (Tree.witness (-1) true))
              (Tree.witness (-95 / 96) true))
            (Tree.witness (-1) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (115 / 192) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-59 / 64) true)
                    (Tree.witness (29 / 48) false))
                  (Tree.witness (7 / 12) false)))
              (Tree.split
                (Tree.witness (5 / 192) false)
                (Tree.witness (-15 / 16) true)))
            (Tree.witness (7 / 192) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-5 / 16) true)
              (Tree.split
                (Tree.witness (1 / 96) false)
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (55 / 96) false))))
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 192) false)
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.split
                    (Tree.witness (-31 / 32) true)
                    (Tree.split
                      (Tree.witness (-65 / 192) true)
                      (Tree.witness (-1) true)))))
              (Tree.witness (1 / 192) false))))))
    (Tree.split
      (Tree.witness (1 / 192) false)
      (Tree.witness (-91 / 96) true)))

private theorem cover3RLRRRLRLRRR : Exterior true false false (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) :=
  check_sound true false false (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 1 cover3RLRRRLRLRRRTree (by decide +kernel)


private theorem cover3RLRRRLRLRR : Exterior true false false (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 0 = (⟨(0), (1 / 4), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 0 (hl.symm ▸ cover3RLRRRLRLRRL) (hr.symm ▸ cover3RLRRRLRLRRR)


private theorem cover3RLRRRLRLR : Exterior true false false (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover3RLRRRLRLRL) (hr.symm ▸ cover3RLRRRLRLRR)


private theorem cover3RLRRRLRL : Exterior true false false (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover3RLRRRLRLL) (hr.symm ▸ cover3RLRRRLRLR)

private def cover3RLRRRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-59 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-5 / 6) true)
                    (Tree.witness (7 / 64) false))
                  (Tree.witness (-85 / 96) true))
                (Tree.witness (-43 / 48) true))
              (Tree.witness (-11 / 12) true)))
          (Tree.split
            (Tree.witness (-59 / 64) true)
            (Tree.split
              (Tree.witness (5 / 48) false)
              (Tree.witness (-175 / 192) true))))
        (Tree.witness (-59 / 64) true))
      (Tree.witness (-179 / 192) true))
    (Tree.witness (-31 / 32) true))

private theorem cover3RLRRRLRRL : Exterior true false false (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1)⟩ : Box) :=
  check_sound true false false (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1)⟩ : Box) 4 cover3RLRRRLRRLTree (by decide +kernel)

private def cover3RLRRRLRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 71) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1 / 4) true)
                    (Tree.witness (-173 / 192) true))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (64 / 23) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.split
                (Tree.witness (-49 / 192) true)
                (Tree.split
                  (Tree.witness (64 / 23) false)
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.split
              (Tree.split
                (Tree.witness (-11 / 12) true)
                (Tree.split
                  (Tree.witness (96 / 37) false)
                  (Tree.witness (-169 / 192) true)))
              (Tree.split
                (Tree.witness (-89 / 96) true)
                (Tree.split
                  (Tree.witness (192 / 71) false)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-181 / 192) true))))))
          (Tree.split
            (Tree.split
              (Tree.witness (-169 / 192) true)
              (Tree.split
                (Tree.witness (-181 / 192) true)
                (Tree.witness (192 / 73) false)))
            (Tree.witness (-89 / 96) true))))
      (Tree.split
        (Tree.witness (192 / 65) false)
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 73) false)
            (Tree.split
              (Tree.witness (121 / 192) false)
              (Tree.witness (96 / 37) false)))
          (Tree.witness (96 / 37) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 71) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-59 / 64) true)
                (Tree.witness (12 / 5) false))
              (Tree.witness (-49 / 192) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-91 / 96) true)
                (Tree.witness (192 / 73) false))
              (Tree.witness (-49 / 192) true))
            (Tree.witness (-181 / 192) true))))
      (Tree.witness (96 / 37) false)))

private theorem cover3RLRRRLRRRLLL : Exterior true false false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 2 cover3RLRRRLRRRLLLTree (by decide +kernel)

private def cover3RLRRRLRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-163 / 192) true)
      (Tree.split
        (Tree.witness (96 / 37) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (41 / 64) false)
              (Tree.witness (64 / 27) false))
            (Tree.witness (-11 / 12) true))
          (Tree.witness (-11 / 12) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (48 / 19) false)
            (Tree.witness (-57 / 64) true))
          (Tree.witness (-57 / 64) true))
        (Tree.witness (-89 / 96) true))
      (Tree.split
        (Tree.witness (192 / 73) false)
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 77) false)
            (Tree.witness (-175 / 192) true))
          (Tree.witness (-175 / 192) true)))))

private theorem cover3RLRRRLRRRLLR : Exterior true false false (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 2 cover3RLRRRLRRRLLRTree (by decide +kernel)


private theorem cover3RLRRRLRRRLL : Exterior true false false (⟨(0), (1 / 4), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 1 = (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 1 = (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1 / 4), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover3RLRRRLRRRLLL) (hr.symm ▸ cover3RLRRRLRRRLLR)

private def cover3RLRRRLRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-27 / 32) true)
        (Tree.witness (64 / 23) false))
      (Tree.split
        (Tree.witness (1 / 12) false)
        (Tree.witness (96 / 35) false)))
    (Tree.witness (-167 / 192) true))

private theorem cover3RLRRRLRRRLR : Exterior true false false (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 1 cover3RLRRRLRRRLRTree (by decide +kernel)


private theorem cover3RLRRRLRRRL : Exterior true false false (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 0 = (⟨(0), (1 / 4), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover3RLRRRLRRRLL) (hr.symm ▸ cover3RLRRRLRRRLR)

private def cover3RLRRRLRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (59 / 96) false))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-15 / 16) true))
          (Tree.witness (-55 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.witness (29 / 48) false)
            (Tree.split
              (Tree.split
                (Tree.witness (113 / 192) false)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (7 / 12) false)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-181 / 192) true)
                  (Tree.witness (7 / 12) false))
                (Tree.split
                  (Tree.witness (-185 / 192) true)
                  (Tree.split
                    (Tree.witness (64 / 25) false)
                    (Tree.witness (29 / 48) false))))))
          (Tree.witness (-21 / 64) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-47 / 48) true))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-47 / 48) true)
                  (Tree.witness (64 / 27) false))
                (Tree.witness (-7 / 24) true))))
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (-31 / 32) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (121 / 192) false)
              (Tree.witness (-23 / 24) true))
            (Tree.witness (-185 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-61 / 192) true)
              (Tree.witness (-95 / 96) true))
            (Tree.witness (-191 / 192) true))))
      (Tree.split
        (Tree.witness (-1) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-185 / 192) true)
                  (Tree.split
                    (Tree.witness (192 / 79) false)
                    (Tree.witness (-29 / 96) true)))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (96 / 43) false)))
              (Tree.witness (-95 / 96) true))
            (Tree.witness (-191 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-21 / 64) true)
              (Tree.witness (-1) true))
            (Tree.witness (-1) true))))))

private theorem cover3RLRRRLRRRRL : Exterior true false false (⟨(0), (1 / 4), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) :=
  check_sound true false false (⟨(0), (1 / 4), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 1 cover3RLRRRLRRRRLTree (by decide +kernel)

private def cover3RLRRRLRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-1) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-23 / 24) true)
                  (Tree.split
                    (Tree.witness (96 / 35) false)
                    (Tree.witness (7 / 12) false)))
                (Tree.witness (-89 / 96) true))
              (Tree.witness (-31 / 32) true))
            (Tree.witness (-187 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-61 / 192) true)
              (Tree.witness (-1) true))
            (Tree.witness (-1) true))))
      (Tree.split
        (Tree.witness (-1) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-181 / 192) true)
                (Tree.witness (32 / 13) false))
              (Tree.witness (-1) true))
            (Tree.witness (-1) true))
          (Tree.witness (-1) true))))
    (Tree.witness (-1) true))

private theorem cover3RLRRRLRRRRR : Exterior true false false (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) :=
  check_sound true false false (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 1 cover3RLRRRLRRRRRTree (by decide +kernel)


private theorem cover3RLRRRLRRRR : Exterior true false false (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 0 = (⟨(0), (1 / 4), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 0 (hl.symm ▸ cover3RLRRRLRRRRL) (hr.symm ▸ cover3RLRRRLRRRRR)


private theorem cover3RLRRRLRRR : Exterior true false false (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover3RLRRRLRRRL) (hr.symm ▸ cover3RLRRRLRRRR)


private theorem cover3RLRRRLRR : Exterior true false false (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover3RLRRRLRRL) (hr.symm ▸ cover3RLRRRLRRR)


private theorem cover3RLRRRLR : Exterior true false false (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover3RLRRRLRL) (hr.symm ▸ cover3RLRRRLRR)

public theorem cover3RLRRRLR_checked : Exterior true false false (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := cover3RLRRRLR
private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 18699419) true)
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-50000000 / 18699419) true)))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (7 / 32), (15 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (7 / 32), (15 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLLTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLL_checked : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (7 / 32), (15 / 64)⟩ : Box) := cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLL
private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-50000000 / 18699419) true)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.witness (-50000000 / 18699419) true))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 2 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRLTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRL_checked : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) := cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRL
private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-50000000 / 18699419) true)))
          (Tree.witness (15679283 / 100000000) false)))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.witness (-50000000 / 18699419) true))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) 2 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLLTree : Tree :=
  (Tree.witness (15679283 / 100000000) false)

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (15 / 64), (31 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (15 / 64), (31 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLLTree : Tree :=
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
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-50000000 / 18699419) true)))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-50000000 / 18699419) true)))))
      (Tree.witness (15679283 / 100000000) false)))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 2 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRLTree : Tree :=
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
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (15679283 / 100000000) false)))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 3 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (31 / 128), (63 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (31 / 128), (63 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) true)
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-8 / 3) true)))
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
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-50000000 / 18699419) true))))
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
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-50000000 / 18699419) true)))))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-50000000 / 18699419) true)))))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLRLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-101 / 256), (-201 / 512), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-101 / 256), (-201 / 512), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) 2 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLRLRLTree : Tree :=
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
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (25000000 / 5300587) true))
                        (Tree.witness (15679283 / 100000000) false)))
                    (Tree.witness (25000000 / 5300587) true))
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
            (Tree.witness (25000000 / 5300587) true)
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
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))))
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
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLRLRL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-201 / 512), (-25 / 64), (129 / 256), (259 / 512), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-201 / 512), (-25 / 64), (129 / 256), (259 / 512), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) 3 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLRLRRLLTree : Tree :=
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
                    (Tree.witness (-29 / 48) true)
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.split
                        (Tree.witness (-50000000 / 18699419) true)
                        (Tree.witness (15679283 / 100000000) false))))
                  (Tree.witness (-50000000 / 18699419) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-8 / 3) true)
                (Tree.witness (-29 / 48) true))
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLRLRRLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (9 / 16), (289 / 512), (63 / 256), (127 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (9 / 16), (289 / 512), (63 / 256), (127 / 512)⟩ : Box) 0 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLRLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLRLRRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-50000000 / 18699419) true))
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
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
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-50000000 / 18699419) true))
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-8 / 3) true)
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-1638027 / 6250000) true)))))
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-8 / 3) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.split
                (Tree.witness (-29 / 48) true)
                (Tree.witness (15679283 / 100000000) false)))))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-8 / 3) true)
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-50000000 / 18699419) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-50000000 / 18699419) true)))))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLRLRRLRLL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-201 / 512), (-401 / 1024), (259 / 512), (65 / 128), (9 / 16), (289 / 512), (127 / 512), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-201 / 512), (-401 / 1024), (259 / 512), (65 / 128), (9 / 16), (289 / 512), (127 / 512), (1 / 4)⟩ : Box) 2 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLRLRRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLRLRRLRLRTree : Tree :=
  (Tree.split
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
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.witness (25000000 / 5300587) true)))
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
        (Tree.witness (-60607241 / 100000000) true)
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
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-29 / 48) true))))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLRLRRLRLR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-401 / 1024), (-25 / 64), (259 / 512), (65 / 128), (9 / 16), (289 / 512), (127 / 512), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-401 / 1024), (-25 / 64), (259 / 512), (65 / 128), (9 / 16), (289 / 512), (127 / 512), (1 / 4)⟩ : Box) 2 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLRLRRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLRLRRLRL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (9 / 16), (289 / 512), (127 / 512), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (9 / 16), (289 / 512), (127 / 512), (1 / 4)⟩ : Box) 1 = (⟨(-23 / 128), (-183 / 1024), (-201 / 512), (-401 / 1024), (259 / 512), (65 / 128), (9 / 16), (289 / 512), (127 / 512), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (9 / 16), (289 / 512), (127 / 512), (1 / 4)⟩ : Box) 1 = (⟨(-23 / 128), (-183 / 1024), (-401 / 1024), (-25 / 64), (259 / 512), (65 / 128), (9 / 16), (289 / 512), (127 / 512), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (9 / 16), (289 / 512), (127 / 512), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLRLRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLRLRRLRLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLRLRRLRRTree : Tree :=
  (Tree.split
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
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (15679283 / 100000000) false))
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
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-60607241 / 100000000) true)))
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
              (Tree.witness (-60607241 / 100000000) true))))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (25000000 / 5300587) true)))))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLRLRRLRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (9 / 16), (289 / 512), (127 / 512), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (9 / 16), (289 / 512), (127 / 512), (1 / 4)⟩ : Box) 1 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLRLRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLRLRRLR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (9 / 16), (289 / 512), (127 / 512), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (9 / 16), (289 / 512), (127 / 512), (1 / 4)⟩ : Box) 0 = (⟨(-23 / 128), (-183 / 1024), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (9 / 16), (289 / 512), (127 / 512), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (9 / 16), (289 / 512), (127 / 512), (1 / 4)⟩ : Box) 0 = (⟨(-183 / 1024), (-91 / 512), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (9 / 16), (289 / 512), (127 / 512), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (9 / 16), (289 / 512), (127 / 512), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLRLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLRLRRLRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLRLRRL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (9 / 16), (289 / 512), (63 / 256), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (9 / 16), (289 / 512), (63 / 256), (1 / 4)⟩ : Box) 4 = (⟨(-23 / 128), (-91 / 512), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (9 / 16), (289 / 512), (63 / 256), (127 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (9 / 16), (289 / 512), (63 / 256), (1 / 4)⟩ : Box) 4 = (⟨(-23 / 128), (-91 / 512), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (9 / 16), (289 / 512), (127 / 512), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (9 / 16), (289 / 512), (63 / 256), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLRLRRLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLRLRRRL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (289 / 512), (145 / 256), (63 / 256), (127 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (289 / 512), (145 / 256), (63 / 256), (127 / 512)⟩ : Box) 0 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLRLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLRLRRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-8 / 3) true)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (15679283 / 100000000) false))))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-50000000 / 18699419) true)))))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLRLRRRRLL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-201 / 512), (-401 / 1024), (259 / 512), (65 / 128), (289 / 512), (145 / 256), (127 / 512), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-201 / 512), (-401 / 1024), (259 / 512), (65 / 128), (289 / 512), (145 / 256), (127 / 512), (1 / 4)⟩ : Box) 2 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLRLRRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLRLRRRRLRLTree : Tree :=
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
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (25000000 / 5300587) true))))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLRLRRRRLRL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-401 / 1024), (-25 / 64), (259 / 512), (519 / 1024), (289 / 512), (145 / 256), (127 / 512), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-401 / 1024), (-25 / 64), (259 / 512), (519 / 1024), (289 / 512), (145 / 256), (127 / 512), (1 / 4)⟩ : Box) 3 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLRLRRRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLRLRRRRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (15679283 / 100000000) false))))
          (Tree.witness (-50000000 / 18699419) true))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-60607241 / 100000000) true))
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
                    (Tree.witness (-50000000 / 18699419) true)))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-60607241 / 100000000) true))))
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
              (Tree.witness (25000000 / 5300587) true)))))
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
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLRLRRRRLRRL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-401 / 1024), (-25 / 64), (519 / 1024), (65 / 128), (289 / 512), (579 / 1024), (127 / 512), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-401 / 1024), (-25 / 64), (519 / 1024), (65 / 128), (289 / 512), (579 / 1024), (127 / 512), (1 / 4)⟩ : Box) 4 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLRLRRRRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLRLRRRRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-50000000 / 18699419) true))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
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
                    (Tree.witness (25000000 / 5300587) true)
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
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.split
              (Tree.witness (-29 / 48) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (25000000 / 5300587) true)))))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (-60607241 / 100000000) true))))))))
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
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (15679283 / 100000000) false))))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLRLRRRRLRRR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-401 / 1024), (-25 / 64), (519 / 1024), (65 / 128), (579 / 1024), (145 / 256), (127 / 512), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-401 / 1024), (-25 / 64), (519 / 1024), (65 / 128), (579 / 1024), (145 / 256), (127 / 512), (1 / 4)⟩ : Box) 4 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLRLRRRRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLRLRRRRLRR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-401 / 1024), (-25 / 64), (519 / 1024), (65 / 128), (289 / 512), (145 / 256), (127 / 512), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-401 / 1024), (-25 / 64), (519 / 1024), (65 / 128), (289 / 512), (145 / 256), (127 / 512), (1 / 4)⟩ : Box) 3 = (⟨(-23 / 128), (-183 / 1024), (-401 / 1024), (-25 / 64), (519 / 1024), (65 / 128), (289 / 512), (579 / 1024), (127 / 512), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-401 / 1024), (-25 / 64), (519 / 1024), (65 / 128), (289 / 512), (145 / 256), (127 / 512), (1 / 4)⟩ : Box) 3 = (⟨(-23 / 128), (-183 / 1024), (-401 / 1024), (-25 / 64), (519 / 1024), (65 / 128), (579 / 1024), (145 / 256), (127 / 512), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-401 / 1024), (-25 / 64), (519 / 1024), (65 / 128), (289 / 512), (145 / 256), (127 / 512), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLRLRRRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLRLRRRRLRRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLRLRRRRLR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-401 / 1024), (-25 / 64), (259 / 512), (65 / 128), (289 / 512), (145 / 256), (127 / 512), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-401 / 1024), (-25 / 64), (259 / 512), (65 / 128), (289 / 512), (145 / 256), (127 / 512), (1 / 4)⟩ : Box) 2 = (⟨(-23 / 128), (-183 / 1024), (-401 / 1024), (-25 / 64), (259 / 512), (519 / 1024), (289 / 512), (145 / 256), (127 / 512), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-401 / 1024), (-25 / 64), (259 / 512), (65 / 128), (289 / 512), (145 / 256), (127 / 512), (1 / 4)⟩ : Box) 2 = (⟨(-23 / 128), (-183 / 1024), (-401 / 1024), (-25 / 64), (519 / 1024), (65 / 128), (289 / 512), (145 / 256), (127 / 512), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-401 / 1024), (-25 / 64), (259 / 512), (65 / 128), (289 / 512), (145 / 256), (127 / 512), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLRLRRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLRLRRRRLRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLRLRRRRL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (289 / 512), (145 / 256), (127 / 512), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (289 / 512), (145 / 256), (127 / 512), (1 / 4)⟩ : Box) 1 = (⟨(-23 / 128), (-183 / 1024), (-201 / 512), (-401 / 1024), (259 / 512), (65 / 128), (289 / 512), (145 / 256), (127 / 512), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (289 / 512), (145 / 256), (127 / 512), (1 / 4)⟩ : Box) 1 = (⟨(-23 / 128), (-183 / 1024), (-401 / 1024), (-25 / 64), (259 / 512), (65 / 128), (289 / 512), (145 / 256), (127 / 512), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (289 / 512), (145 / 256), (127 / 512), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLRLRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLRLRRRRLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLRLRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-29 / 48) true)
                  (Tree.witness (15679283 / 100000000) false))))
            (Tree.witness (15679283 / 100000000) false)))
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
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLRLRRRRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (289 / 512), (145 / 256), (127 / 512), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (289 / 512), (145 / 256), (127 / 512), (1 / 4)⟩ : Box) 1 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLRLRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLRLRRRR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (289 / 512), (145 / 256), (127 / 512), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (289 / 512), (145 / 256), (127 / 512), (1 / 4)⟩ : Box) 0 = (⟨(-23 / 128), (-183 / 1024), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (289 / 512), (145 / 256), (127 / 512), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (289 / 512), (145 / 256), (127 / 512), (1 / 4)⟩ : Box) 0 = (⟨(-183 / 1024), (-91 / 512), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (289 / 512), (145 / 256), (127 / 512), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (289 / 512), (145 / 256), (127 / 512), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLRLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLRLRRRRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLRLRRR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (289 / 512), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (289 / 512), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) 4 = (⟨(-23 / 128), (-91 / 512), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (289 / 512), (145 / 256), (63 / 256), (127 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (289 / 512), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) 4 = (⟨(-23 / 128), (-91 / 512), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (289 / 512), (145 / 256), (127 / 512), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (289 / 512), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLRLRRRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLRLRR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) 3 = (⟨(-23 / 128), (-91 / 512), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (9 / 16), (289 / 512), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) 3 = (⟨(-23 / 128), (-91 / 512), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (289 / 512), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLRLRRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLRLR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-201 / 512), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-201 / 512), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) 2 = (⟨(-23 / 128), (-91 / 512), (-201 / 512), (-25 / 64), (129 / 256), (259 / 512), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-201 / 512), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) 2 = (⟨(-23 / 128), (-91 / 512), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-201 / 512), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLRLRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLRL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) 1 = (⟨(-23 / 128), (-91 / 512), (-101 / 256), (-201 / 512), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) 1 = (⟨(-23 / 128), (-91 / 512), (-201 / 512), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLRLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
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
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (15679283 / 100000000) false))))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (15679283 / 100000000) false)))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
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
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) 1 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) 0 = (⟨(-23 / 128), (-91 / 512), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) 0 = (⟨(-91 / 512), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (31 / 128), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (31 / 128), (1 / 4)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (31 / 128), (63 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (31 / 128), (1 / 4)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (31 / 128), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRRTree : Tree :=
  (Tree.split
    (Tree.witness (15679283 / 100000000) false)
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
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
                                      (Tree.witness (-50000000 / 18699419) true)
                                      (Tree.split
                                        (Tree.witness (15679283 / 100000000) false)
                                        (Tree.split
                                          (Tree.split
                                            (Tree.witness (15679283 / 100000000) false)
                                            (Tree.witness (-1638027 / 6250000) true))
                                          (Tree.witness (15679283 / 100000000) false))))
                                    (Tree.witness (15679283 / 100000000) false)))
                                (Tree.witness (15679283 / 100000000) false))))
                          (Tree.witness (15679283 / 100000000) false)))
                      (Tree.witness (15679283 / 100000000) false))))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false))))
      (Tree.witness (15679283 / 100000000) false)))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 4 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 3 = (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 3 = (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 2 = (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 2 = (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 1 = (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 1 = (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRRTree : Tree :=
  (Tree.witness (15679283 / 100000000) false)

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 1 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 0 = (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 0 = (⟨(-45 / 256), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (15 / 64), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (15 / 64), (1 / 4)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (15 / 64), (1 / 4)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (15 / 64), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLRTree : Tree :=
  (Tree.witness (15679283 / 100000000) false)

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) 4 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) 3 = (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) 3 = (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRRLLTree : Tree :=
  (Tree.witness (-60607241 / 100000000) true)

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRRLL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (15 / 64), (31 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (15 / 64), (31 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRRLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-50000000 / 18699419) true)
    (Tree.split
      (Tree.split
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
                      (Tree.split
                        (Tree.witness (-50000000 / 18699419) true)
                        (Tree.witness (-60607241 / 100000000) true))
                      (Tree.witness (-60607241 / 100000000) true)))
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
                                (Tree.split
                                  (Tree.witness (-50000000 / 18699419) true)
                                  (Tree.witness (-60607241 / 100000000) true))
                                (Tree.witness (-60607241 / 100000000) true)))
                            (Tree.split
                              (Tree.witness (-60607241 / 100000000) true)
                              (Tree.split
                                (Tree.split
                                  (Tree.witness (-50000000 / 18699419) true)
                                  (Tree.split
                                    (Tree.split
                                      (Tree.witness (-60607241 / 100000000) true)
                                      (Tree.witness (-8 / 3) true))
                                    (Tree.witness (-50000000 / 18699419) true)))
                                (Tree.witness (-29 / 48) true))))
                          (Tree.witness (-50000000 / 18699419) true)))
                      (Tree.split
                        (Tree.witness (-50000000 / 18699419) true)
                        (Tree.witness (-60607241 / 100000000) true)))))
                (Tree.witness (-50000000 / 18699419) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) true)
                      (Tree.witness (-60607241 / 100000000) true)))
                  (Tree.witness (-8 / 3) true))
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-50000000 / 18699419) true)
                        (Tree.split
                          (Tree.split
                            (Tree.split
                              (Tree.witness (15679283 / 100000000) false)
                              (Tree.split
                                (Tree.witness (-50000000 / 18699419) true)
                                (Tree.split
                                  (Tree.witness (-50000000 / 18699419) true)
                                  (Tree.witness (-60607241 / 100000000) true))))
                            (Tree.witness (15679283 / 100000000) false))
                          (Tree.witness (-50000000 / 18699419) true)))
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (-60607241 / 100000000) true)))))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-50000000 / 18699419) true)))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-60607241 / 100000000) true))))))
      (Tree.witness (-50000000 / 18699419) true)))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRRLRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 1 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (-50000000 / 18699419) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRRLRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 1 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRRLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 0 = (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 0 = (⟨(-45 / 256), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRRLRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (15 / 64), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (15 / 64), (1 / 4)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (15 / 64), (1 / 4)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (15 / 64), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRRLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (15679283 / 100000000) false)
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-50000000 / 18699419) true)))
      (Tree.witness (15679283 / 100000000) false)))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) 4 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) 3 = (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) 3 = (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) 2 = (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) 2 = (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) 1 = (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) 1 = (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRRR)

public theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRR_checked : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) := cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRR
private def cover5LLRRRRRRRLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-127 / 192) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-96 / 73) false)
                          (Tree.witness (25000000 / 5300587) true))
                        (Tree.witness (-11 / 16) true))))
                  (Tree.witness (-50000000 / 38852541) false))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRRLLL : Exterior false true false (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) 0 cover5LLRRRRRRRLRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRRLLRLLLTree : Tree :=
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
                  (Tree.witness (-48 / 37) false)
                  (Tree.witness (-43 / 64) true))
                (Tree.witness (192 / 41) true))))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-11 / 16) true))
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (192 / 43) true)
                  (Tree.witness (-65 / 96) true)))))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (32 / 7) true)))

private theorem cover5LLRRRRRRRLRRLLRLLL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 3 cover5LLRRRRRRRLRRLLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRRLLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.split
        (Tree.witness (32 / 7) true)
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (25000000 / 5300587) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 145) false)
          (Tree.witness (-43 / 64) true))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (48 / 11) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 49) false)
                (Tree.witness (192 / 43) true))
              (Tree.witness (-96 / 71) false)))
          (Tree.witness (192 / 41) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 11) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 43) true)
                      (Tree.witness (-96 / 71) false))
                    (Tree.witness (32 / 7) true))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-21 / 32) true)
                        (Tree.split
                          (Tree.witness (-60607241 / 100000000) true)
                          (Tree.witness (192 / 43) true)))
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.witness (64 / 15) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (64 / 15) true)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (96 / 23) true)
                      (Tree.witness (-4 / 3) false))
                    (Tree.witness (48 / 11) true))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-60607241 / 100000000) true)
                          (Tree.witness (48 / 11) true))
                        (Tree.split
                          (Tree.witness (-60607241 / 100000000) true)
                          (Tree.witness (192 / 47) true)))
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-60607241 / 100000000) true))))))
          (Tree.witness (48 / 11) true)))))

private theorem cover5LLRRRRRRRLRRLLRLLR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 3 cover5LLRRRRRRRLRRLLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRRLLRLL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRRLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRRLLRLLR)

private def cover5LLRRRRRRRLRRLLRLRTree : Tree :=
  (Tree.witness (32 / 7) true)

private theorem cover5LLRRRRRRRLRRLLRLR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 2 cover5LLRRRRRRRLRRLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRRLLRL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRRLLRLR)

private def cover5LLRRRRRRRLRRLLRRLLTree : Tree :=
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
                  (Tree.witness (32 / 7) true)
                  (Tree.witness (-133 / 192) true))))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-67 / 96) true))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.witness (192 / 43) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (48 / 11) true)
                  (Tree.witness (-65 / 96) true))
                (Tree.witness (48 / 11) true))))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 43) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (48 / 11) true)
                  (Tree.witness (-133 / 192) true))
                (Tree.witness (48 / 11) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (192 / 43) true)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (48 / 11) true)
                      (Tree.witness (-127 / 192) true))
                    (Tree.witness (-2 / 3) true))
                  (Tree.witness (-43 / 64) true)))))
          (Tree.witness (192 / 43) true)))))

private theorem cover5LLRRRRRRRLRRLLRRLL : Exterior false true false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 3 cover5LLRRRRRRRLRRLLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRRLLRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-60607241 / 100000000) true)
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (192 / 43) true)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (48 / 11) true)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.split
                          (Tree.witness (-60607241 / 100000000) true)
                          (Tree.witness (64 / 15) true))))
                    (Tree.witness (192 / 43) true))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.split
                          (Tree.witness (-60607241 / 100000000) true)
                          (Tree.witness (64 / 15) true)))
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-60607241 / 100000000) true)))))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-65 / 96) true))
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5LLRRRRRRRLRRLLRRLR : Exterior false true false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 3 cover5LLRRRRRRRLRRLLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRRLLRRL : Exterior false true false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRRLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRRLLRRLR)

private def cover5LLRRRRRRRLRRLLRRRTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRRLLRRR : Exterior false true false (⟨(-1 / 8), (0), (-1 / 8), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (0), (-1 / 8), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 2 cover5LLRRRRRRRLRRLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRRLLRR : Exterior false true false (⟨(-1 / 8), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 8), (0), (-1 / 8), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRRLLRRR)


private theorem cover5LLRRRRRRRLRRLLR : Exterior false true false (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 4), (-1 / 8), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 8), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRRLLRR)


private theorem cover5LLRRRRRRRLRRLL : Exterior false true false (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (0), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (0), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (0), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRRLLR)

public theorem cover5LLRRRRRRRLRRLL_checked : Exterior false true false (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (0), (1 / 2)⟩ : Box) := cover5LLRRRRRRRLRRLL
private def cover7LLRLRRRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.witness (-64 / 19) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (8 / 5) false)
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 61) false)
                (Tree.split
                  (Tree.witness (3 / 2) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (32 / 21) false)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (3 / 2) false)))
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.witness (48 / 31) false)))
          (Tree.witness (192 / 119) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (192 / 127) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (192 / 127) false))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (96 / 65) false)
                (Tree.split
                  (Tree.witness (192 / 131) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 133) false)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (24 / 17) false)))
                    (Tree.witness (64 / 43) false))))))
          (Tree.witness (64 / 43) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 137) false)
              (Tree.witness (192 / 127) false))
            (Tree.split
              (Tree.witness (-96 / 67) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 21) false)
                  (Tree.split
                    (Tree.witness (-64 / 45) false)
                    (Tree.witness (64 / 41) false)))
                (Tree.witness (-24 / 17) false))))
          (Tree.witness (192 / 131) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-3 / 2) false)
            (Tree.split
              (Tree.witness (-96 / 65) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 127) false)
                  (Tree.witness (-32 / 21) false))
                (Tree.witness (-192 / 133) false))))
          (Tree.split
            (Tree.witness (16 / 11) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-64 / 43) false))
              (Tree.witness (64 / 45) false)))))))

private theorem cover7LLRLRRRRLRL : Exterior false false false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 1 cover7LLRLRRRRLRLTree (by decide +kernel)

public theorem cover7LLRLRRRRLRL_checked : Exterior false false false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := cover7LLRLRRRRLRL
private def cover7LLRLRRRRLRRRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-67 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 133) false)
            (Tree.split
              (Tree.witness (-37 / 96) true)
              (Tree.split
                (Tree.witness (-23 / 64) true)
                (Tree.witness (-192 / 133) false))))
          (Tree.witness (-77 / 192) true))
        (Tree.split
          (Tree.witness (-64 / 43) false)
          (Tree.witness (-73 / 192) true))))
    (Tree.split
      (Tree.witness (32 / 21) false)
      (Tree.split
        (Tree.witness (3 / 2) false)
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 127) false)
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 43) false)
                (Tree.witness (-16 / 11) false))
              (Tree.witness (64 / 43) false)))
          (Tree.witness (32 / 21) false)))))

private theorem cover7LLRLRRRRLRRRRLRL : Exterior false false false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (0), (3 / 4), (1), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (0), (3 / 4), (1), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 1 cover7LLRLRRRRLRRRRLRLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRRLRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-23 / 64) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-19 / 48) true)
            (Tree.split
              (Tree.witness (-35 / 96) true)
              (Tree.split
                (Tree.witness (-71 / 192) true)
                (Tree.split
                  (Tree.witness (-16 / 11) false)
                  (Tree.witness (-13 / 32) true)))))
          (Tree.split
            (Tree.witness (-13 / 32) true)
            (Tree.split
              (Tree.witness (-17 / 48) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-73 / 192) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-43 / 96) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-25 / 64) true)
                      (Tree.witness (-137 / 192) true))
                    (Tree.witness (-23 / 32) true))
                  (Tree.witness (-5 / 12) true))))))
        (Tree.witness (-41 / 96) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-3 / 8) true)
            (Tree.split
              (Tree.witness (-23 / 64) true)
              (Tree.witness (-3 / 2) false)))
          (Tree.split
            (Tree.witness (-73 / 192) true)
            (Tree.split
              (Tree.witness (-65 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-64 / 43) false)
                    (Tree.split
                      (Tree.witness (-35 / 96) true)
                      (Tree.witness (-3 / 4) true)))
                  (Tree.witness (-19 / 48) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-96 / 65) false)
                    (Tree.split
                      (Tree.witness (-23 / 64) true)
                      (Tree.witness (-143 / 192) true)))
                  (Tree.witness (-73 / 192) true))))))
        (Tree.witness (-77 / 192) true))))

private theorem cover7LLRLRRRRLRRRRLRRL : Exterior false false false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (3 / 4), (1), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (3 / 4), (1), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 2 cover7LLRLRRRRLRRRRLRRLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRRLRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192 / 53) true)
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 53) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 13) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (48 / 13) true)
                    (Tree.witness (-139 / 192) true))
                  (Tree.witness (-47 / 64) true)))
              (Tree.witness (-25 / 64) true))
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 65) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (64 / 43) false)
                      (Tree.split
                        (Tree.witness (-139 / 192) true)
                        (Tree.witness (-71 / 192) true)))
                    (Tree.witness (-23 / 32) true))
                  (Tree.witness (-47 / 64) true)))
              (Tree.witness (3 / 2) false))))
        (Tree.witness (96 / 25) true)))
    (Tree.witness (32 / 9) true))

private theorem cover7LLRLRRRRLRRRRLRRRLL : Exterior false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-1), (-7 / 8), (3 / 4), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-1), (-7 / 8), (3 / 4), (1)⟩ : Box) 4 cover7LLRLRRRRLRRRRLRRRLLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRRLRRRLRLLTree : Tree :=
  (Tree.witness (96 / 67) false)

private theorem cover7LLRLRRRRLRRRRLRRRLRLL : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-1 / 8), (0), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (-1 / 16), (-1 / 8), (0), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) 1 cover7LLRLRRRRLRRRRLRRRLRLLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRRLRRRLRLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (192 / 131) false)
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 131) false)
        (Tree.split
          (Tree.witness (-11 / 32) true)
          (Tree.witness (16 / 11) false)))
      (Tree.witness (-17 / 48) true)))

private theorem cover7LLRLRRRRLRRRRLRRRLRLRLL : Exterior false false false (⟨(-1 / 16), (0), (-1 / 8), (-1 / 16), (3 / 4), (13 / 16), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 16), (0), (-1 / 8), (-1 / 16), (3 / 4), (13 / 16), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) 3 cover7LLRLRRRRLRRRRLRRRLRLRLLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRRLRRRLRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-11 / 32) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 43) false)
                  (Tree.witness (-35 / 48) true))
                (Tree.witness (-35 / 96) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-1 / 3) true)
                  (Tree.split
                    (Tree.witness (-17 / 48) true)
                    (Tree.witness (-3 / 4) true)))
                (Tree.witness (-35 / 96) true))))
          (Tree.witness (32 / 9) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 65) false)
                  (Tree.witness (-3 / 4) true))
                (Tree.witness (-35 / 96) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-65 / 192) true)
                  (Tree.witness (-3 / 4) true))
                (Tree.witness (-23 / 64) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-3 / 4) true)
                (Tree.witness (-23 / 64) true))
              (Tree.split
                (Tree.witness (-3 / 4) true)
                (Tree.witness (-17 / 48) true))))
          (Tree.split
            (Tree.witness (32 / 9) true)
            (Tree.witness (-145 / 192) true))))
      (Tree.witness (192 / 131) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-21 / 64) true)
          (Tree.split
            (Tree.witness (96 / 65) false)
            (Tree.split
              (Tree.witness (16 / 11) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (16 / 11) false)
                  (Tree.witness (-49 / 64) true))
                (Tree.witness (96 / 65) false)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-65 / 192) true)
                  (Tree.witness (-143 / 192) true))
                (Tree.witness (-23 / 64) true))
              (Tree.witness (-1 / 3) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-3 / 4) true)
                (Tree.witness (-17 / 48) true))
              (Tree.split
                (Tree.witness (-71 / 96) true)
                (Tree.witness (-17 / 48) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-49 / 64) true)
                (Tree.witness (64 / 43) false))
              (Tree.split
                (Tree.witness (-49 / 64) true)
                (Tree.witness (16 / 11) false)))
            (Tree.witness (-145 / 192) true))))
      (Tree.split
        (Tree.witness (-67 / 192) true)
        (Tree.split
          (Tree.witness (-71 / 192) true)
          (Tree.witness (16 / 11) false)))))

private theorem cover7LLRLRRRRLRRRRLRRRLRLRLR : Exterior false false false (⟨(-1 / 16), (0), (-1 / 8), (-1 / 16), (13 / 16), (7 / 8), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 16), (0), (-1 / 8), (-1 / 16), (13 / 16), (7 / 8), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) 3 cover7LLRLRRRRLRRRRLRRRLRLRLRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRRLRRRLRLRL : Exterior false false false (⟨(-1 / 16), (0), (-1 / 8), (-1 / 16), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 16), (0), (-1 / 8), (-1 / 16), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) 2 = (⟨(-1 / 16), (0), (-1 / 8), (-1 / 16), (3 / 4), (13 / 16), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 16), (0), (-1 / 8), (-1 / 16), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) 2 = (⟨(-1 / 16), (0), (-1 / 8), (-1 / 16), (13 / 16), (7 / 8), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 16), (0), (-1 / 8), (-1 / 16), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) 2 (hl.symm ▸ cover7LLRLRRRRLRRRRLRRRLRLRLL) (hr.symm ▸ cover7LLRLRRRRLRRRRLRRRLRLRLR)

private def cover7LLRLRRRRLRRRRLRRRLRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (64 / 17) true)
    (Tree.split
      (Tree.witness (48 / 13) true)
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 53) true)
          (Tree.witness (-37 / 48) true))
        (Tree.witness (192 / 53) true))))

private theorem cover7LLRLRRRRLRRRRLRRRLRLRR : Exterior false false false (⟨(-1 / 16), (0), (-1 / 16), (0), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 16), (0), (-1 / 16), (0), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) 2 cover7LLRLRRRRLRRRRLRRRLRLRRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRRLRRRLRLR : Exterior false false false (⟨(-1 / 16), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 16), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) 1 = (⟨(-1 / 16), (0), (-1 / 8), (-1 / 16), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 16), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) 1 = (⟨(-1 / 16), (0), (-1 / 16), (0), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 16), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) 1 (hl.symm ▸ cover7LLRLRRRRLRRRRLRRRLRLRL) (hr.symm ▸ cover7LLRLRRRRLRRRRLRRRLRLRR)


private theorem cover7LLRLRRRRLRRRRLRRRLRL : Exterior false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) 0 = (⟨(-1 / 8), (-1 / 16), (-1 / 8), (0), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) 0 = (⟨(-1 / 16), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) 0 (hl.symm ▸ cover7LLRLRRRRLRRRRLRRRLRLL) (hr.symm ▸ cover7LLRLRRRRLRRRRLRRRLRLR)

private def cover7LLRLRRRRLRRRRLRRRLRRTree : Tree :=
  (Tree.witness (96 / 65) false)

private theorem cover7LLRLRRRRLRRRRLRRRLRR : Exterior false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (7 / 8), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (7 / 8), (1)⟩ : Box) 0 cover7LLRLRRRRLRRRRLRRRLRRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRRLRRRLR : Exterior false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (3 / 4), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (3 / 4), (1)⟩ : Box) 4 = (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (3 / 4), (1)⟩ : Box) 4 = (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (7 / 8), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (3 / 4), (1)⟩ : Box) 4 (hl.symm ▸ cover7LLRLRRRRLRRRRLRRRLRL) (hr.symm ▸ cover7LLRLRRRRLRRRRLRRRLRR)


private theorem cover7LLRLRRRRLRRRRLRRRL : Exterior false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 3 = (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-1), (-7 / 8), (3 / 4), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 3 = (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 3 (hl.symm ▸ cover7LLRLRRRRLRRRRLRRRLL) (hr.symm ▸ cover7LLRLRRRRLRRRRLRRRLR)

private def cover7LLRLRRRRLRRRRLRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (3 / 2) false)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 127) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (3 / 2) false)
                    (Tree.split
                      (Tree.witness (96 / 65) false)
                      (Tree.split
                        (Tree.witness (-17 / 24) true)
                        (Tree.witness (-35 / 96) true))))
                  (Tree.witness (48 / 13) true)))
              (Tree.witness (32 / 21) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 131) false)
                (Tree.witness (-23 / 32) true))
              (Tree.witness (3 / 2) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 133) false)
                (Tree.witness (-67 / 96) true))
              (Tree.witness (16 / 11) false))))
        (Tree.witness (48 / 13) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-17 / 24) true)
              (Tree.split
                (Tree.witness (-25 / 64) true)
                (Tree.split
                  (Tree.witness (-27 / 64) true)
                  (Tree.witness (-35 / 48) true))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-47 / 64) true)
                        (Tree.witness (-73 / 192) true))
                      (Tree.split
                        (Tree.witness (-47 / 64) true)
                        (Tree.witness (-71 / 192) true)))
                    (Tree.witness (-35 / 48) true))
                  (Tree.witness (-71 / 96) true))
                (Tree.witness (-143 / 192) true))
              (Tree.split
                (Tree.witness (96 / 65) false)
                (Tree.split
                  (Tree.witness (-19 / 48) true)
                  (Tree.witness (-139 / 192) true)))))
          (Tree.split
            (Tree.witness (-45 / 64) true)
            (Tree.split
              (Tree.witness (-143 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-25 / 64) true)
                  (Tree.witness (-47 / 64) true))
                (Tree.witness (-71 / 96) true)))))
        (Tree.split
          (Tree.witness (48 / 13) true)
          (Tree.witness (-3 / 4) true))))
    (Tree.split
      (Tree.witness (192 / 127) false)
      (Tree.split
        (Tree.witness (-79 / 192) true)
        (Tree.witness (192 / 53) true))))

private theorem cover7LLRLRRRRLRRRRLRRRRL : Exterior false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (7 / 8), (1), (-1), (-7 / 8), (3 / 4), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (7 / 8), (1), (-1), (-7 / 8), (3 / 4), (1)⟩ : Box) 4 cover7LLRLRRRRLRRRRLRRRRLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRRLRRRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 65) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 65) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-96 / 65) false)
                      (Tree.split
                        (Tree.witness (-17 / 48) true)
                        (Tree.witness (96 / 65) false)))
                    (Tree.witness (-23 / 64) true)))
                (Tree.witness (-3 / 2) false))
              (Tree.witness (16 / 11) false)))
          (Tree.witness (64 / 43) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-3 / 2) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-3 / 2) false)
                    (Tree.witness (-23 / 64) true))
                  (Tree.witness (-1 / 3) true))
                (Tree.witness (-96 / 65) false))
              (Tree.split
                (Tree.witness (192 / 133) false)
                (Tree.witness (-3 / 2) false))))
          (Tree.witness (192 / 133) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 65) false)
          (Tree.split
            (Tree.witness (-96 / 65) false)
            (Tree.split
              (Tree.witness (-71 / 192) true)
              (Tree.witness (192 / 131) false))))
        (Tree.witness (-192 / 127) false)))
    (Tree.split
      (Tree.witness (16 / 11) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-35 / 48) true)
          (Tree.witness (192 / 53) true))
        (Tree.split
          (Tree.witness (-192 / 127) false)
          (Tree.witness (16 / 11) false)))))

private theorem cover7LLRLRRRRLRRRRLRRRRRLL : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-1 / 8), (0), (7 / 8), (1), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (-1 / 16), (-1 / 8), (0), (7 / 8), (1), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) 1 cover7LLRLRRRRLRRRRLRRRRRLLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRRLRRRRRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-47 / 64) true)
                (Tree.witness (-23 / 64) true))
              (Tree.split
                (Tree.witness (-139 / 192) true)
                (Tree.witness (-23 / 64) true)))
            (Tree.split
              (Tree.witness (-139 / 192) true)
              (Tree.split
                (Tree.witness (-3 / 4) true)
                (Tree.witness (-11 / 32) true))))
          (Tree.witness (-71 / 96) true))
        (Tree.witness (-143 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-3 / 8) true)
          (Tree.witness (96 / 65) false))
        (Tree.split
          (Tree.witness (-3 / 8) true)
          (Tree.split
            (Tree.witness (192 / 131) false)
            (Tree.witness (-3 / 4) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-67 / 192) true)
                    (Tree.witness (-3 / 4) true))
                  (Tree.witness (-3 / 4) true))
                (Tree.witness (-17 / 48) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-67 / 192) true)
                    (Tree.witness (-71 / 96) true))
                  (Tree.witness (-143 / 192) true))
                (Tree.witness (-17 / 48) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-3 / 4) true)
                (Tree.witness (-11 / 32) true))
              (Tree.split
                (Tree.witness (-3 / 4) true)
                (Tree.witness (-11 / 32) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-49 / 64) true)
                (Tree.witness (16 / 11) false))
              (Tree.split
                (Tree.witness (-49 / 64) true)
                (Tree.split
                  (Tree.witness (192 / 131) false)
                  (Tree.witness (-73 / 96) true))))
            (Tree.witness (-73 / 96) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-71 / 96) true)
              (Tree.split
                (Tree.witness (-49 / 64) true)
                (Tree.witness (-11 / 32) true)))
            (Tree.witness (-73 / 96) true))
          (Tree.witness (-37 / 48) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-71 / 192) true)
          (Tree.witness (64 / 45) false))
        (Tree.split
          (Tree.witness (-35 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 67) false)
              (Tree.split
                (Tree.witness (-3 / 4) true)
                (Tree.witness (-23 / 64) true)))
            (Tree.witness (-71 / 96) true))))))

private theorem cover7LLRLRRRRLRRRRLRRRRRLRLL : Exterior false false false (⟨(-1 / 16), (0), (-1 / 8), (-1 / 16), (7 / 8), (15 / 16), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 16), (0), (-1 / 8), (-1 / 16), (7 / 8), (15 / 16), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) 3 cover7LLRLRRRRLRRRRLRRRRRLRLLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRRLRRRRRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-143 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-35 / 96) true)
          (Tree.witness (-139 / 192) true))
        (Tree.witness (-47 / 64) true)))
    (Tree.split
      (Tree.witness (-71 / 96) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-17 / 48) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-145 / 192) true)
                (Tree.witness (-67 / 192) true))
              (Tree.split
                (Tree.witness (-3 / 4) true)
                (Tree.witness (-67 / 192) true)))
            (Tree.witness (-143 / 192) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-23 / 64) true)
            (Tree.witness (-3 / 4) true))
          (Tree.witness (-49 / 64) true)))))

private theorem cover7LLRLRRRRLRRRRLRRRRRLRLR : Exterior false false false (⟨(-1 / 16), (0), (-1 / 8), (-1 / 16), (15 / 16), (1), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 16), (0), (-1 / 8), (-1 / 16), (15 / 16), (1), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) 3 cover7LLRLRRRRLRRRRLRRRRRLRLRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRRLRRRRRLRL : Exterior false false false (⟨(-1 / 16), (0), (-1 / 8), (-1 / 16), (7 / 8), (1), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 16), (0), (-1 / 8), (-1 / 16), (7 / 8), (1), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) 2 = (⟨(-1 / 16), (0), (-1 / 8), (-1 / 16), (7 / 8), (15 / 16), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 16), (0), (-1 / 8), (-1 / 16), (7 / 8), (1), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) 2 = (⟨(-1 / 16), (0), (-1 / 8), (-1 / 16), (15 / 16), (1), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 16), (0), (-1 / 8), (-1 / 16), (7 / 8), (1), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) 2 (hl.symm ▸ cover7LLRLRRRRLRRRRLRRRRRLRLL) (hr.symm ▸ cover7LLRLRRRRLRRRRLRRRRRLRLR)

private def cover7LLRLRRRRLRRRRLRRRRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-49 / 64) true)
        (Tree.witness (192 / 53) true))
      (Tree.split
        (Tree.witness (-37 / 48) true)
        (Tree.split
          (Tree.witness (192 / 55) true)
          (Tree.witness (-73 / 96) true))))
    (Tree.witness (-73 / 96) true))

private theorem cover7LLRLRRRRLRRRRLRRRRRLRR : Exterior false false false (⟨(-1 / 16), (0), (-1 / 16), (0), (7 / 8), (1), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 16), (0), (-1 / 16), (0), (7 / 8), (1), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) 2 cover7LLRLRRRRLRRRRLRRRRRLRRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRRLRRRRRLR : Exterior false false false (⟨(-1 / 16), (0), (-1 / 8), (0), (7 / 8), (1), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 16), (0), (-1 / 8), (0), (7 / 8), (1), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) 1 = (⟨(-1 / 16), (0), (-1 / 8), (-1 / 16), (7 / 8), (1), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 16), (0), (-1 / 8), (0), (7 / 8), (1), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) 1 = (⟨(-1 / 16), (0), (-1 / 16), (0), (7 / 8), (1), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 16), (0), (-1 / 8), (0), (7 / 8), (1), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) 1 (hl.symm ▸ cover7LLRLRRRRLRRRRLRRRRRLRL) (hr.symm ▸ cover7LLRLRRRRLRRRRLRRRRRLRR)


private theorem cover7LLRLRRRRLRRRRLRRRRRL : Exterior false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (7 / 8), (1), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 8), (0), (7 / 8), (1), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) 0 = (⟨(-1 / 8), (-1 / 16), (-1 / 8), (0), (7 / 8), (1), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 8), (0), (7 / 8), (1), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) 0 = (⟨(-1 / 16), (0), (-1 / 8), (0), (7 / 8), (1), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (7 / 8), (1), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) 0 (hl.symm ▸ cover7LLRLRRRRLRRRRLRRRRRLL) (hr.symm ▸ cover7LLRLRRRRLRRRRLRRRRRLR)

private def cover7LLRLRRRRLRRRRLRRRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (192 / 133) false)
    (Tree.split
      (Tree.witness (-71 / 192) true)
      (Tree.witness (24 / 17) false)))

private theorem cover7LLRLRRRRLRRRRLRRRRRR : Exterior false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (7 / 8), (1), (-7 / 8), (-3 / 4), (7 / 8), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (7 / 8), (1), (-7 / 8), (-3 / 4), (7 / 8), (1)⟩ : Box) 0 cover7LLRLRRRRLRRRRLRRRRRRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRRLRRRRR : Exterior false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (7 / 8), (1), (-7 / 8), (-3 / 4), (3 / 4), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 8), (0), (7 / 8), (1), (-7 / 8), (-3 / 4), (3 / 4), (1)⟩ : Box) 4 = (⟨(-1 / 8), (0), (-1 / 8), (0), (7 / 8), (1), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 8), (0), (7 / 8), (1), (-7 / 8), (-3 / 4), (3 / 4), (1)⟩ : Box) 4 = (⟨(-1 / 8), (0), (-1 / 8), (0), (7 / 8), (1), (-7 / 8), (-3 / 4), (7 / 8), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (7 / 8), (1), (-7 / 8), (-3 / 4), (3 / 4), (1)⟩ : Box) 4 (hl.symm ▸ cover7LLRLRRRRLRRRRLRRRRRL) (hr.symm ▸ cover7LLRLRRRRLRRRRLRRRRRR)


private theorem cover7LLRLRRRRLRRRRLRRRR : Exterior false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (7 / 8), (1), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 8), (0), (7 / 8), (1), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 3 = (⟨(-1 / 8), (0), (-1 / 8), (0), (7 / 8), (1), (-1), (-7 / 8), (3 / 4), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 8), (0), (7 / 8), (1), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 3 = (⟨(-1 / 8), (0), (-1 / 8), (0), (7 / 8), (1), (-7 / 8), (-3 / 4), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (7 / 8), (1), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 3 (hl.symm ▸ cover7LLRLRRRRLRRRRLRRRRL) (hr.symm ▸ cover7LLRLRRRRLRRRRLRRRRR)


private theorem cover7LLRLRRRRLRRRRLRRR : Exterior false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (1), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (1), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 2 = (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (1), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 2 = (⟨(-1 / 8), (0), (-1 / 8), (0), (7 / 8), (1), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (1), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 2 (hl.symm ▸ cover7LLRLRRRRLRRRRLRRRL) (hr.symm ▸ cover7LLRLRRRRLRRRRLRRRR)


private theorem cover7LLRLRRRRLRRRRLRR : Exterior false false false (⟨(-1 / 8), (0), (-1 / 4), (0), (3 / 4), (1), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 4), (0), (3 / 4), (1), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 1 = (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (3 / 4), (1), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 4), (0), (3 / 4), (1), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 1 = (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (1), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (0), (-1 / 4), (0), (3 / 4), (1), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 1 (hl.symm ▸ cover7LLRLRRRRLRRRRLRRL) (hr.symm ▸ cover7LLRLRRRRLRRRRLRRR)


private theorem cover7LLRLRRRRLRRRRLR : Exterior false false false (⟨(-1 / 4), (0), (-1 / 4), (0), (3 / 4), (1), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1 / 4), (0), (3 / 4), (1), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 0 = (⟨(-1 / 4), (-1 / 8), (-1 / 4), (0), (3 / 4), (1), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1 / 4), (0), (3 / 4), (1), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 0 = (⟨(-1 / 8), (0), (-1 / 4), (0), (3 / 4), (1), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 4), (0), (-1 / 4), (0), (3 / 4), (1), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 0 (hl.symm ▸ cover7LLRLRRRRLRRRRLRL) (hr.symm ▸ cover7LLRLRRRRLRRRRLRR)

public theorem cover7LLRLRRRRLRRRRLR_checked : Exterior false false false (⟨(-1 / 4), (0), (-1 / 4), (0), (3 / 4), (1), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) := cover7LLRLRRRRLRRRRLR

end CFM.Six.PhaseCover
