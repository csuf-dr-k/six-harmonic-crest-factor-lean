module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover3RLRRRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-85 / 96) true)
          (Tree.witness (17 / 192) false))
        (Tree.witness (-167 / 192) true))
      (Tree.witness (-5 / 6) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-43 / 48) true)
          (Tree.witness (32 / 7) false))
        (Tree.witness (-85 / 96) true))
      (Tree.split
        (Tree.witness (17 / 192) false)
        (Tree.witness (-59 / 64) true))))

private theorem cover3RLRRRRLLLL : Exterior true false false (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 cover3RLRRRRLLLLTree (by decide +kernel)

private def cover3RLRRRRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-63 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-61 / 64) true)
                    (Tree.witness (1 / 24) false))
                  (Tree.witness (-187 / 192) true))
                (Tree.split
                  (Tree.witness (1 / 24) false)
                  (Tree.witness (-47 / 48) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (5 / 96) false)
                  (Tree.witness (-191 / 192) true))
                (Tree.witness (-89 / 96) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-63 / 64) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (5 / 192) false)
                            (Tree.witness (-31 / 32) true))
                          (Tree.witness (7 / 192) false))
                        (Tree.witness (1 / 24) false))
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-29 / 96) true)
                            (Tree.split
                              (Tree.witness (-1) true)
                              (Tree.witness (-29 / 96) true)))
                          (Tree.split
                            (Tree.witness (-59 / 192) true)
                            (Tree.split
                              (Tree.witness (-1) true)
                              (Tree.witness (-29 / 96) true))))
                        (Tree.split
                          (Tree.witness (25000000 / 5300587) false)
                          (Tree.witness (1 / 24) false)))))
                  (Tree.witness (-1) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-95 / 96) true)
                    (Tree.witness (1 / 32) false))
                  (Tree.witness (-1) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) false)
                  (Tree.witness (-1) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (1 / 64) false))
                  (Tree.witness (-1) true))))))
        (Tree.witness (-1) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-191 / 192) true)
          (Tree.split
            (Tree.witness (-59 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (1 / 32) false)
                  (Tree.witness (-1) true))
                (Tree.witness (-187 / 192) true))
              (Tree.witness (-47 / 48) true))))
        (Tree.witness (-1) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.witness (192 / 43) false))
        (Tree.witness (-1) true))
      (Tree.witness (-185 / 192) true)))

private theorem cover3RLRRRRLLLR : Exterior true false false (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound true false false (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 0 cover3RLRRRRLLLRTree (by decide +kernel)


private theorem cover3RLRRRRLLL : Exterior true false false (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover3RLRRRRLLLL) (hr.symm ▸ cover3RLRRRRLLLR)

private def cover3RLRRRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (96 / 73) true)
      (Tree.split
        (Tree.split
          (Tree.witness (5 / 64) false)
          (Tree.split
            (Tree.witness (32 / 9) false)
            (Tree.witness (5 / 96) false)))
        (Tree.witness (96 / 29) false)))
    (Tree.witness (32 / 9) false))

private theorem cover3RLRRRRLLRL : Exterior true false false (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 0 cover3RLRRRRLLRLTree (by decide +kernel)

private def cover3RLRRRRLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (7 / 192) false)
              (Tree.witness (24 / 19) true))
            (Tree.witness (1 / 24) false))
          (Tree.split
            (Tree.split
              (Tree.witness (5 / 192) false)
              (Tree.witness (24 / 19) true))
            (Tree.witness (1 / 32) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (1 / 32) false)
                  (Tree.split
                    (Tree.witness (-61 / 192) true)
                    (Tree.witness (5 / 192) false)))
                (Tree.witness (5 / 192) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (29 / 48) false)
                  (Tree.split
                    (Tree.witness (109 / 192) false)
                    (Tree.split
                      (Tree.witness (37 / 64) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-1) true)
                          (Tree.witness (109 / 192) false))
                        (Tree.witness (-1) true)))))
                (Tree.witness (9 / 16) false)))
            (Tree.split
              (Tree.witness (1 / 96) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (19 / 32) false)
                      (Tree.witness (1 / 32) false))
                    (Tree.witness (-47 / 48) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (19 / 32) false)
                      (Tree.split
                        (Tree.witness (-59 / 192) true)
                        (Tree.witness (-1) true)))
                    (Tree.witness (-95 / 96) true)))
                (Tree.witness (113 / 192) false))))
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 64) false)
              (Tree.split
                (Tree.witness (-191 / 192) true)
                (Tree.witness (19 / 32) false)))
            (Tree.split
              (Tree.witness (1 / 192) false)
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (1 / 48) false))))))
      (Tree.split
        (Tree.witness (5 / 8) false)
        (Tree.split
          (Tree.witness (55 / 96) false)
          (Tree.split
            (Tree.witness (37 / 64) false)
            (Tree.witness (1 / 96) false)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 151) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-95 / 96) true)
                (Tree.witness (192 / 149) true))
              (Tree.witness (-191 / 192) true)))
          (Tree.witness (-23 / 24) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (53 / 96) false))
              (Tree.witness (-1) true))
            (Tree.witness (-47 / 48) true))
          (Tree.witness (-1) true)))
      (Tree.witness (192 / 155) true)))

private theorem cover3RLRRRRLLRRLL : Exterior true false false (⟨(1 / 2), (3 / 4), (-1), (-3 / 4), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) :=
  check_sound true false false (⟨(1 / 2), (3 / 4), (-1), (-3 / 4), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 2 cover3RLRRRRLLRRLLTree (by decide +kernel)

private def cover3RLRRRRLLRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (5 / 192) false)
    (Tree.split
      (Tree.witness (-61 / 64) true)
      (Tree.split
        (Tree.witness (96 / 79) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (113 / 192) false)
              (Tree.witness (6 / 5) true))
            (Tree.split
              (Tree.witness (1 / 96) false)
              (Tree.witness (-47 / 48) true)))
          (Tree.split
            (Tree.witness (192 / 161) true)
            (Tree.witness (1 / 96) false))))))

private theorem cover3RLRRRRLLRRLR : Exterior true false false (⟨(1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) :=
  check_sound true false false (⟨(1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 2 cover3RLRRRRLLRRLRTree (by decide +kernel)


private theorem cover3RLRRRRLLRRL : Exterior true false false (⟨(1 / 2), (3 / 4), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (3 / 4), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 1 = (⟨(1 / 2), (3 / 4), (-1), (-3 / 4), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (3 / 4), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 1 = (⟨(1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(1 / 2), (3 / 4), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 1 (hl.symm ▸ cover3RLRRRRLLRRLL) (hr.symm ▸ cover3RLRRRRLLRRLR)

private def cover3RLRRRRLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 49) false)
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 11) false)
              (Tree.witness (5 / 192) false))
            (Tree.witness (32 / 7) false)))
        (Tree.split
          (Tree.witness (64 / 19) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1 / 192) false)
                (Tree.witness (113 / 192) false))
              (Tree.witness (1 / 192) false))
            (Tree.witness (96 / 25) false))))
      (Tree.witness (32 / 9) false))
    (Tree.split
      (Tree.witness (1 / 64) false)
      (Tree.split
        (Tree.witness (-1) true)
        (Tree.witness (64 / 19) false))))

private theorem cover3RLRRRRLLRRR : Exterior true false false (⟨(3 / 4), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) :=
  check_sound true false false (⟨(3 / 4), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 1 cover3RLRRRRLLRRRTree (by decide +kernel)


private theorem cover3RLRRRRLLRR : Exterior true false false (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 0 = (⟨(1 / 2), (3 / 4), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 0 = (⟨(3 / 4), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 0 (hl.symm ▸ cover3RLRRRRLLRRL) (hr.symm ▸ cover3RLRRRRLLRRR)


private theorem cover3RLRRRRLLR : Exterior true false false (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) 4 = (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) 4 = (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover3RLRRRRLLRL) (hr.symm ▸ cover3RLRRRRLLRR)


private theorem cover3RLRRRRLL : Exterior true false false (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover3RLRRRRLLL) (hr.symm ▸ cover3RLRRRRLLR)

private def cover3RLRRRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-59 / 64) true)
    (Tree.split
      (Tree.witness (3) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.witness (64 / 53) true))
            (Tree.witness (-1) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.split
                (Tree.witness (-181 / 192) true)
                (Tree.witness (-1) true)))
            (Tree.witness (-1) true)))
        (Tree.witness (-1) true))))

private theorem cover3RLRRRRLR : Exterior true false false (⟨(1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true false false (⟨(1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) 3 cover3RLRRRRLRTree (by decide +kernel)


private theorem cover3RLRRRRL : Exterior true false false (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover3RLRRRRLL) (hr.symm ▸ cover3RLRRRRLR)

private def cover3RLRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-169 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 16) false)
              (Tree.witness (-27 / 32) true))
            (Tree.witness (-55 / 64) true))
          (Tree.split
            (Tree.split
              (Tree.witness (5 / 96) false)
              (Tree.witness (-161 / 192) true))
            (Tree.witness (-55 / 64) true)))
        (Tree.witness (5 / 192) false)))
    (Tree.split
      (Tree.witness (-47 / 48) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (17 / 192) false)
            (Tree.witness (-15 / 16) true))
          (Tree.witness (48 / 17) false))
        (Tree.witness (-1) true))))

private theorem cover3RLRRRRR : Exterior true false false (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true false false (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 cover3RLRRRRRTree (by decide +kernel)


private theorem cover3RLRRRR : Exterior true false false (⟨(1 / 2), (1), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(1 / 2), (1), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover3RLRRRRL) (hr.symm ▸ cover3RLRRRRR)

public theorem cover3RLRRRR_checked : Exterior true false false (⟨(1 / 2), (1), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := cover3RLRRRR
private def cover5LLRRRRRLLLRLRRLLLRRRRRRRLTree : Tree :=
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
                      (Tree.witness (192 / 37) true))
                    (Tree.split
                      (Tree.witness (-115 / 192) true)
                      (Tree.split
                        (Tree.witness (192 / 37) true)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (15679283 / 100000000) false)
                            (Tree.witness (-19 / 32) true))
                          (Tree.witness (192 / 37) true)))))
                  (Tree.witness (-19 / 32) true))
                (Tree.split
                  (Tree.witness (192 / 37) true)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-113 / 192) true)))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (31 / 192) false)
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
                                    (Tree.witness (-64 / 25) true)
                                    (Tree.witness (-19 / 32) true))
                                  (Tree.witness (-115 / 192) true)))
                              (Tree.witness (15679283 / 100000000) false))
                            (Tree.witness (-29 / 48) true))
                          (Tree.witness (-115 / 192) true))
                        (Tree.witness (-29 / 48) true)))
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (192 / 37) true))
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRLLLRLRRLLLRRRRRRRL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) 0 cover5LLRRRRRLLLRLRRLLLRRRRRRRLTree (by decide +kernel)

public theorem cover5LLRRRRRLLLRLRRLLLRRRRRRRL_checked : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) := cover5LLRRRRRLLLRLRRLLLRRRRRRRL
private def cover5LLRRRRRLRLRLRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-15 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.witness (11 / 64) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (16 / 3) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (-15 / 64) true)
                  (Tree.witness (15679283 / 100000000) false))))))
        (Tree.witness (15679283 / 100000000) false)))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRLRLRLRLLLLL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) 3 cover5LLRRRRRLRLRLRLLLLLTree (by decide +kernel)

public theorem cover5LLRRRRRLRLRLRLLLLL_checked : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) := cover5LLRRRRRLRLRLRLLLLL
private def cover5LLRRRRRLRLRLRLLLLRLRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-50000000 / 18699419) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-50000000 / 38852541) false)))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRRL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (1 / 8), (3 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (1 / 8), (3 / 16)⟩ : Box) 0 cover5LLRRRRRLRLRLRLLLLRLRLRRRLTree (by decide +kernel)

public theorem cover5LLRRRRRLRLRLRLLLLRLRLRRRL_checked : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (1 / 8), (3 / 16)⟩ : Box) := cover5LLRRRRRLRLRLRLLLLRLRLRRRL
private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 37) true)
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-96 / 37) true)
                    (Tree.split
                      (Tree.witness (-64 / 25) true)
                      (Tree.split
                        (Tree.witness (31 / 192) false)
                        (Tree.witness (-64 / 25) true))))
                  (Tree.split
                    (Tree.witness (-96 / 37) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (-96 / 37) true)))))
                (Tree.split
                  (Tree.witness (-96 / 37) true)
                  (Tree.split
                    (Tree.witness (-96 / 37) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.witness (-25 / 96) true)
                        (Tree.witness (-96 / 37) true))))))
              (Tree.witness (-64 / 25) true)))
          (Tree.split
            (Tree.witness (-96 / 37) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (64 / 13) true)
                          (Tree.witness (15679283 / 100000000) false))
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-96 / 37) true)
                            (Tree.witness (-1638027 / 6250000) true))
                          (Tree.split
                            (Tree.witness (15679283 / 100000000) false)
                            (Tree.witness (-1638027 / 6250000) true)))))
                    (Tree.witness (31 / 192) false)))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-96 / 37) true)))))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.witness (-192 / 73) true)
          (Tree.witness (15679283 / 100000000) false))))
    (Tree.witness (-50000000 / 18699419) true))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLLLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-27 / 64), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-27 / 64), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) 2 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLLLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLLLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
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
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLLLRLLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (33 / 64), (3 / 16), (13 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (33 / 64), (3 / 16), (13 / 64)⟩ : Box) 0 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLLLRLLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLLLRLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 13) true)
              (Tree.witness (-96 / 37) true))
            (Tree.witness (96 / 19) true))
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 13) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (64 / 13) true))
                (Tree.witness (31 / 192) false)))
            (Tree.witness (64 / 13) true)))
        (Tree.witness (64 / 13) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (31 / 192) false)
              (Tree.witness (-96 / 37) true))
            (Tree.split
              (Tree.witness (31 / 192) false)
              (Tree.split
                (Tree.witness (64 / 13) true)
                (Tree.witness (15679283 / 100000000) false))))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 13) true)
              (Tree.witness (-96 / 37) true))
            (Tree.witness (64 / 13) true))
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 13) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (31 / 192) false)
                  (Tree.witness (64 / 13) true))
                (Tree.witness (31 / 192) false)))
            (Tree.witness (64 / 13) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 25) true)
            (Tree.witness (-115 / 192) true))
          (Tree.witness (-29 / 48) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 37) true)
            (Tree.witness (64 / 13) true))
          (Tree.split
            (Tree.witness (-96 / 37) true)
            (Tree.split
              (Tree.witness (64 / 13) true)
              (Tree.witness (-19 / 32) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 37) true)
          (Tree.witness (-19 / 32) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 37) true)
            (Tree.split
              (Tree.witness (64 / 13) true)
              (Tree.witness (-96 / 37) true)))
          (Tree.split
            (Tree.witness (-96 / 37) true)
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 13) true)
                (Tree.split
                  (Tree.witness (31 / 192) false)
                  (Tree.witness (64 / 13) true)))
              (Tree.witness (-96 / 37) true)))))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLLLRLLRLL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-27 / 64), (-53 / 128), (15 / 32), (31 / 64), (1 / 2), (33 / 64), (13 / 64), (7 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-27 / 64), (-53 / 128), (15 / 32), (31 / 64), (1 / 2), (33 / 64), (13 / 64), (7 / 32)⟩ : Box) 2 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLLLRLLRLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLLLRLLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (64 / 13) true)
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (64 / 13) true))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (64 / 13) true)
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 13) true)
              (Tree.witness (-115 / 192) true))
            (Tree.witness (-115 / 192) true))))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLLLRLLRLR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-53 / 128), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (33 / 64), (13 / 64), (7 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-53 / 128), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (33 / 64), (13 / 64), (7 / 32)⟩ : Box) 2 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLLLRLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLLLRLLRL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (33 / 64), (13 / 64), (7 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (33 / 64), (13 / 64), (7 / 32)⟩ : Box) 1 = (⟨(-3 / 16), (-23 / 128), (-27 / 64), (-53 / 128), (15 / 32), (31 / 64), (1 / 2), (33 / 64), (13 / 64), (7 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (33 / 64), (13 / 64), (7 / 32)⟩ : Box) 1 = (⟨(-3 / 16), (-23 / 128), (-53 / 128), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (33 / 64), (13 / 64), (7 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (33 / 64), (13 / 64), (7 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLLLRLLRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLLLRLLRLR)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLLLRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 13) true)
                (Tree.split
                  (Tree.witness (64 / 13) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (64 / 13) true))))
              (Tree.witness (96 / 19) true))
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (64 / 13) true))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (64 / 13) true))))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-29 / 48) true)
                    (Tree.witness (64 / 13) true))
                  (Tree.split
                    (Tree.witness (-115 / 192) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-96 / 37) true)
                        (Tree.witness (64 / 13) true))
                      (Tree.split
                        (Tree.witness (-96 / 37) true)
                        (Tree.witness (-115 / 192) true)))))
                (Tree.witness (-115 / 192) true))
              (Tree.witness (-19 / 32) true))
            (Tree.witness (-115 / 192) true)))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.witness (-96 / 37) true)
                      (Tree.witness (15679283 / 100000000) false)))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-96 / 37) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (64 / 13) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-29 / 48) true)))
            (Tree.witness (15679283 / 100000000) false)))))
    (Tree.split
      (Tree.split
        (Tree.witness (64 / 13) true)
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (64 / 13) true)))
      (Tree.witness (-115 / 192) true)))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLLLRLLRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (33 / 64), (13 / 64), (7 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (33 / 64), (13 / 64), (7 / 32)⟩ : Box) 1 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLLLRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLLLRLLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (33 / 64), (13 / 64), (7 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (33 / 64), (13 / 64), (7 / 32)⟩ : Box) 0 = (⟨(-3 / 16), (-23 / 128), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (33 / 64), (13 / 64), (7 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (33 / 64), (13 / 64), (7 / 32)⟩ : Box) 0 = (⟨(-23 / 128), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (33 / 64), (13 / 64), (7 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (33 / 64), (13 / 64), (7 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLLLRLLRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLLLRLLRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLLLRLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (33 / 64), (3 / 16), (7 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (33 / 64), (3 / 16), (7 / 32)⟩ : Box) 4 = (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (33 / 64), (3 / 16), (13 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (33 / 64), (3 / 16), (7 / 32)⟩ : Box) 4 = (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (33 / 64), (13 / 64), (7 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (33 / 64), (3 / 16), (7 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLLLRLLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLLLRLLR)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLLLRLRTree : Tree :=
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
                    (Tree.witness (31 / 192) false)
                    (Tree.witness (-96 / 37) true))
                  (Tree.split
                    (Tree.witness (31 / 192) false)
                    (Tree.split
                      (Tree.witness (64 / 13) true)
                      (Tree.witness (15679283 / 100000000) false))))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.witness (31 / 192) false)
              (Tree.split
                (Tree.witness (-96 / 37) true)
                (Tree.split
                  (Tree.witness (-96 / 37) true)
                  (Tree.split
                    (Tree.witness (31 / 192) false)
                    (Tree.witness (-96 / 37) true)))))
            (Tree.witness (31 / 192) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (64 / 13) true))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-115 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (64 / 13) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-115 / 192) true)
                        (Tree.witness (64 / 13) true))
                      (Tree.witness (-192 / 73) true)))
                  (Tree.witness (64 / 13) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (64 / 13) true)
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.split
                      (Tree.witness (-19 / 32) true)
                      (Tree.witness (31 / 192) false)))
                  (Tree.split
                    (Tree.witness (64 / 13) true)
                    (Tree.witness (-60607241 / 100000000) true)))))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-192 / 73) true))
                  (Tree.split
                    (Tree.witness (31 / 192) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (64 / 13) true))
                      (Tree.witness (15679283 / 100000000) false))))
                (Tree.witness (15679283 / 100000000) false))))))
      (Tree.witness (15679283 / 100000000) false)))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLLLRLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (33 / 64), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (33 / 64), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) 4 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLLLRL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) 3 = (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (33 / 64), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) 3 = (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (33 / 64), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLLLRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLLLRLR)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 37) true)
          (Tree.witness (-115 / 192) true))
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
                    (Tree.witness (-96 / 37) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-29 / 48) true)
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.split
                            (Tree.witness (-192 / 73) true)
                            (Tree.witness (15679283 / 100000000) false))))
                      (Tree.witness (-60607241 / 100000000) true)))
                  (Tree.witness (-115 / 192) true))))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.witness (-192 / 73) true)
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLLLRR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) 3 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLLLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) 2 = (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) 2 = (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLLLRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLLLRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) 1 = (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-27 / 64), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) 1 = (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLLLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLLLR)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (31 / 192) false)
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (-96 / 37) true)
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (15679283 / 100000000) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-29 / 48) true))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) 1 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) 0 = (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) 0 = (⟨(-11 / 64), (-5 / 32), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLLR)

public theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLL_checked : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) := cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLLTree : Tree :=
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
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.witness (5 / 32) false)))
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.witness (15679283 / 100000000) false)))
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.witness (15679283 / 100000000) false)))
                    (Tree.witness (25000000 / 5300587) true))))))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (131 / 256), (525 / 1024), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (131 / 256), (525 / 1024), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.witness (25000000 / 5300587) true))))))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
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
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (25000000 / 5300587) true)))
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (-60607241 / 100000000) true)))))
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
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (25000000 / 5300587) true))))
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (131 / 512), (33 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 149) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.witness (-50000000 / 38852541) false))
                      (Tree.witness (25000000 / 5300587) true))))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (5 / 32) false))))
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (-50000000 / 38852541) false))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-50000000 / 38852541) false))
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
                        (Tree.split
                          (Tree.witness (25000000 / 5300587) true)
                          (Tree.split
                            (Tree.witness (15679283 / 100000000) false)
                            (Tree.witness (25000000 / 5300587) true))))
                      (Tree.witness (25000000 / 5300587) true)))
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (25000000 / 5300587) true))))))
            (Tree.witness (25000000 / 5300587) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (-192 / 149) false)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-50000000 / 38852541) false)))))
      (Tree.witness (-50000000 / 38852541) false)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRLLL : Exterior false true false (⟨(-23 / 128), (-367 / 2048), (-197 / 512), (-787 / 2048), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-367 / 2048), (-197 / 512), (-787 / 2048), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.witness (25000000 / 5300587) true))
      (Tree.witness (-192 / 149) false)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRLLR : Exterior false true false (⟨(-23 / 128), (-367 / 2048), (-787 / 2048), (-393 / 1024), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-367 / 2048), (-787 / 2048), (-393 / 1024), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRLL : Exterior false true false (⟨(-23 / 128), (-367 / 2048), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-367 / 2048), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 1 = (⟨(-23 / 128), (-367 / 2048), (-197 / 512), (-787 / 2048), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-367 / 2048), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 1 = (⟨(-23 / 128), (-367 / 2048), (-787 / 2048), (-393 / 1024), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-367 / 2048), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRLRLLLTree : Tree :=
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
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-60607241 / 100000000) true))))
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
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-192 / 149) false))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-60607241 / 100000000) true))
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
                (Tree.witness (-60607241 / 100000000) true))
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
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (25000000 / 5300587) true))))))
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRLRLLL : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (525 / 1024), (1051 / 2048), (591 / 1024), (1183 / 2048), (131 / 512), (263 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (525 / 1024), (1051 / 2048), (591 / 1024), (1183 / 2048), (131 / 512), (263 / 1024)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRLRLLRLTree : Tree :=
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
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRLRLLRL : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (525 / 1024), (1051 / 2048), (1183 / 2048), (37 / 64), (131 / 512), (525 / 2048)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (525 / 1024), (1051 / 2048), (1183 / 2048), (37 / 64), (131 / 512), (525 / 2048)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRLRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRLRLLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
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
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRLRLLRRLLL : Exterior false true false (⟨(-367 / 2048), (-733 / 4096), (-197 / 512), (-1575 / 4096), (525 / 1024), (2101 / 4096), (1183 / 2048), (37 / 64), (525 / 2048), (263 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-733 / 4096), (-197 / 512), (-1575 / 4096), (525 / 1024), (2101 / 4096), (1183 / 2048), (37 / 64), (525 / 2048), (263 / 1024)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRLRLLRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRLRLLRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-50000000 / 38852541) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (15679283 / 100000000) false))))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (25000000 / 5300587) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (25000000 / 5300587) true))))
              (Tree.witness (5 / 32) false))
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-192 / 149) false))
            (Tree.witness (-50000000 / 38852541) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-192 / 149) false))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.witness (25000000 / 5300587) true)))))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-1638027 / 6250000) true))))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRLRLLRRLLR : Exterior false true false (⟨(-367 / 2048), (-733 / 4096), (-197 / 512), (-1575 / 4096), (2101 / 4096), (1051 / 2048), (1183 / 2048), (37 / 64), (525 / 2048), (263 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-733 / 4096), (-197 / 512), (-1575 / 4096), (2101 / 4096), (1051 / 2048), (1183 / 2048), (37 / 64), (525 / 2048), (263 / 1024)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRLRLLRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRLRLLRRLL : Exterior false true false (⟨(-367 / 2048), (-733 / 4096), (-197 / 512), (-1575 / 4096), (525 / 1024), (1051 / 2048), (1183 / 2048), (37 / 64), (525 / 2048), (263 / 1024)⟩ : Box) := by
  have hl : left (⟨(-367 / 2048), (-733 / 4096), (-197 / 512), (-1575 / 4096), (525 / 1024), (1051 / 2048), (1183 / 2048), (37 / 64), (525 / 2048), (263 / 1024)⟩ : Box) 2 = (⟨(-367 / 2048), (-733 / 4096), (-197 / 512), (-1575 / 4096), (525 / 1024), (2101 / 4096), (1183 / 2048), (37 / 64), (525 / 2048), (263 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-367 / 2048), (-733 / 4096), (-197 / 512), (-1575 / 4096), (525 / 1024), (1051 / 2048), (1183 / 2048), (37 / 64), (525 / 2048), (263 / 1024)⟩ : Box) 2 = (⟨(-367 / 2048), (-733 / 4096), (-197 / 512), (-1575 / 4096), (2101 / 4096), (1051 / 2048), (1183 / 2048), (37 / 64), (525 / 2048), (263 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-367 / 2048), (-733 / 4096), (-197 / 512), (-1575 / 4096), (525 / 1024), (1051 / 2048), (1183 / 2048), (37 / 64), (525 / 2048), (263 / 1024)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRLRLLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRLRLLRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRLRLLRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRLRLLRRLR : Exterior false true false (⟨(-367 / 2048), (-733 / 4096), (-1575 / 4096), (-787 / 2048), (525 / 1024), (1051 / 2048), (1183 / 2048), (37 / 64), (525 / 2048), (263 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-733 / 4096), (-1575 / 4096), (-787 / 2048), (525 / 1024), (1051 / 2048), (1183 / 2048), (37 / 64), (525 / 2048), (263 / 1024)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRLRLLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRLRLLRRL : Exterior false true false (⟨(-367 / 2048), (-733 / 4096), (-197 / 512), (-787 / 2048), (525 / 1024), (1051 / 2048), (1183 / 2048), (37 / 64), (525 / 2048), (263 / 1024)⟩ : Box) := by
  have hl : left (⟨(-367 / 2048), (-733 / 4096), (-197 / 512), (-787 / 2048), (525 / 1024), (1051 / 2048), (1183 / 2048), (37 / 64), (525 / 2048), (263 / 1024)⟩ : Box) 1 = (⟨(-367 / 2048), (-733 / 4096), (-197 / 512), (-1575 / 4096), (525 / 1024), (1051 / 2048), (1183 / 2048), (37 / 64), (525 / 2048), (263 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-367 / 2048), (-733 / 4096), (-197 / 512), (-787 / 2048), (525 / 1024), (1051 / 2048), (1183 / 2048), (37 / 64), (525 / 2048), (263 / 1024)⟩ : Box) 1 = (⟨(-367 / 2048), (-733 / 4096), (-1575 / 4096), (-787 / 2048), (525 / 1024), (1051 / 2048), (1183 / 2048), (37 / 64), (525 / 2048), (263 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-367 / 2048), (-733 / 4096), (-197 / 512), (-787 / 2048), (525 / 1024), (1051 / 2048), (1183 / 2048), (37 / 64), (525 / 2048), (263 / 1024)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRLRLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRLRLLRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRLRLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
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
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (25000000 / 5300587) true)))))
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-60607241 / 100000000) true)))))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true)))))
            (Tree.witness (15679283 / 100000000) false)))))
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
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRLRLLRRR : Exterior false true false (⟨(-733 / 4096), (-183 / 1024), (-197 / 512), (-787 / 2048), (525 / 1024), (1051 / 2048), (1183 / 2048), (37 / 64), (525 / 2048), (263 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-733 / 4096), (-183 / 1024), (-197 / 512), (-787 / 2048), (525 / 1024), (1051 / 2048), (1183 / 2048), (37 / 64), (525 / 2048), (263 / 1024)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRLRLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRLRLLRR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (525 / 1024), (1051 / 2048), (1183 / 2048), (37 / 64), (525 / 2048), (263 / 1024)⟩ : Box) := by
  have hl : left (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (525 / 1024), (1051 / 2048), (1183 / 2048), (37 / 64), (525 / 2048), (263 / 1024)⟩ : Box) 0 = (⟨(-367 / 2048), (-733 / 4096), (-197 / 512), (-787 / 2048), (525 / 1024), (1051 / 2048), (1183 / 2048), (37 / 64), (525 / 2048), (263 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (525 / 1024), (1051 / 2048), (1183 / 2048), (37 / 64), (525 / 2048), (263 / 1024)⟩ : Box) 0 = (⟨(-733 / 4096), (-183 / 1024), (-197 / 512), (-787 / 2048), (525 / 1024), (1051 / 2048), (1183 / 2048), (37 / 64), (525 / 2048), (263 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (525 / 1024), (1051 / 2048), (1183 / 2048), (37 / 64), (525 / 2048), (263 / 1024)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRLRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRLRLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRLRLLR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (525 / 1024), (1051 / 2048), (1183 / 2048), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) := by
  have hl : left (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (525 / 1024), (1051 / 2048), (1183 / 2048), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 4 = (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (525 / 1024), (1051 / 2048), (1183 / 2048), (37 / 64), (131 / 512), (525 / 2048)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (525 / 1024), (1051 / 2048), (1183 / 2048), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 4 = (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (525 / 1024), (1051 / 2048), (1183 / 2048), (37 / 64), (525 / 2048), (263 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (525 / 1024), (1051 / 2048), (1183 / 2048), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRLRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRLRLL : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (525 / 1024), (1051 / 2048), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) := by
  have hl : left (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (525 / 1024), (1051 / 2048), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 3 = (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (525 / 1024), (1051 / 2048), (591 / 1024), (1183 / 2048), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (525 / 1024), (1051 / 2048), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 3 = (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (525 / 1024), (1051 / 2048), (1183 / 2048), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (525 / 1024), (1051 / 2048), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRLRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRLRLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-60607241 / 100000000) true)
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
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (25000000 / 5300587) true)))
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true)))))
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRLRLRL : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (591 / 1024), (1183 / 2048), (131 / 512), (263 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (591 / 1024), (1183 / 2048), (131 / 512), (263 / 1024)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRLRLRRLTree : Tree :=
  (Tree.witness (-60607241 / 100000000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRLRLRRL : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (1183 / 2048), (37 / 64), (131 / 512), (525 / 2048)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (1183 / 2048), (37 / 64), (131 / 512), (525 / 2048)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRLRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRLRLRRRTree : Tree :=
  (Tree.split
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
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-1638027 / 6250000) true)))
                  (Tree.witness (-50000000 / 38852541) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (25000000 / 5300587) true)))
                  (Tree.witness (-60607241 / 100000000) true)))))
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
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
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (-60607241 / 100000000) true)))
                    (Tree.split
                      (Tree.witness (-50000000 / 38852541) false)
                      (Tree.witness (-1638027 / 6250000) true)))
                  (Tree.witness (-50000000 / 38852541) false))))))
        (Tree.witness (-50000000 / 38852541) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.witness (-192 / 149) false)
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.witness (-50000000 / 38852541) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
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
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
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
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRLRLRRR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (1183 / 2048), (37 / 64), (525 / 2048), (263 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (1183 / 2048), (37 / 64), (525 / 2048), (263 / 1024)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRLRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRLRLRR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (1183 / 2048), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) := by
  have hl : left (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (1183 / 2048), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 4 = (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (1183 / 2048), (37 / 64), (131 / 512), (525 / 2048)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (1183 / 2048), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 4 = (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (1183 / 2048), (37 / 64), (525 / 2048), (263 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (1183 / 2048), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRLRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRLRLR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) := by
  have hl : left (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 3 = (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (591 / 1024), (1183 / 2048), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 3 = (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (1183 / 2048), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRLRL : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) := by
  have hl : left (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 2 = (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (525 / 1024), (1051 / 2048), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 2 = (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (25000000 / 5300587) true)))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRLRR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRLR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) := by
  have hl : left (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 1 = (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 1 = (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 0 = (⟨(-23 / 128), (-367 / 2048), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 0 = (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-192 / 149) false)))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-192 / 149) false))
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-192 / 149) false))))
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.witness (25000000 / 5300587) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRRL : Exterior false true false (⟨(-23 / 128), (-367 / 2048), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-367 / 2048), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRRRLLTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRRRLL : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (525 / 1024), (1051 / 2048), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (525 / 1024), (1051 / 2048), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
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
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) true))))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRRRLRL : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (591 / 1024), (1183 / 2048), (263 / 1024), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (591 / 1024), (1183 / 2048), (263 / 1024), (33 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRRRLRRLLTree : Tree :=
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
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (-192 / 149) false)
                    (Tree.witness (25000000 / 5300587) true))))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.witness (-192 / 149) false)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRRRLRRLL : Exterior false true false (⟨(-367 / 2048), (-733 / 4096), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (1183 / 2048), (37 / 64), (263 / 1024), (527 / 2048)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-733 / 4096), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (1183 / 2048), (37 / 64), (263 / 1024), (527 / 2048)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRRRLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRRRLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-50000000 / 38852541) false)))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-1638027 / 6250000) true))))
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
              (Tree.witness (25000000 / 5300587) true)))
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
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-60607241 / 100000000) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRRRLRRLR : Exterior false true false (⟨(-733 / 4096), (-183 / 1024), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (1183 / 2048), (37 / 64), (263 / 1024), (527 / 2048)⟩ : Box) :=
  check_sound false true false (⟨(-733 / 4096), (-183 / 1024), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (1183 / 2048), (37 / 64), (263 / 1024), (527 / 2048)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRRRLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRRRLRRL : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (1183 / 2048), (37 / 64), (263 / 1024), (527 / 2048)⟩ : Box) := by
  have hl : left (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (1183 / 2048), (37 / 64), (263 / 1024), (527 / 2048)⟩ : Box) 0 = (⟨(-367 / 2048), (-733 / 4096), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (1183 / 2048), (37 / 64), (263 / 1024), (527 / 2048)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (1183 / 2048), (37 / 64), (263 / 1024), (527 / 2048)⟩ : Box) 0 = (⟨(-733 / 4096), (-183 / 1024), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (1183 / 2048), (37 / 64), (263 / 1024), (527 / 2048)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (1183 / 2048), (37 / 64), (263 / 1024), (527 / 2048)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRRRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRRRLRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRRRLRRRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRRRLRRR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (1183 / 2048), (37 / 64), (527 / 2048), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (1183 / 2048), (37 / 64), (527 / 2048), (33 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRRRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRRRLRR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (1183 / 2048), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (1183 / 2048), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) 4 = (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (1183 / 2048), (37 / 64), (263 / 1024), (527 / 2048)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (1183 / 2048), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) 4 = (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (1183 / 2048), (37 / 64), (527 / 2048), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (1183 / 2048), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRRRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRRRLR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) 3 = (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (591 / 1024), (1183 / 2048), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) 3 = (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (1183 / 2048), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRRRL : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) 2 = (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (525 / 1024), (1051 / 2048), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) 2 = (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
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
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRRRR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRRR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) 1 = (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) 1 = (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) 0 = (⟨(-23 / 128), (-367 / 2048), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) 0 = (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 3 = (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 3 = (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 2 = (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (131 / 256), (525 / 1024), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 2 = (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 1 = (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 1 = (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRLR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRL_checked : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRL
private def cover6LLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-4) true)
            (Tree.witness (64 / 37) false))
          (Tree.split
            (Tree.split
              (Tree.witness (19 / 48) false)
              (Tree.split
                (Tree.witness (65 / 192) false)
                (Tree.split
                  (Tree.witness (-43 / 192) true)
                  (Tree.witness (1 / 3) false))))
            (Tree.split
              (Tree.split
                (Tree.witness (19 / 48) false)
                (Tree.witness (-96 / 23) true))
              (Tree.witness (192 / 115) false))))
        (Tree.split
          (Tree.split
            (Tree.witness (65 / 192) false)
            (Tree.witness (96 / 65) false))
          (Tree.witness (65 / 192) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 15) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 15) true)
              (Tree.witness (-23 / 96) true))
            (Tree.split
              (Tree.witness (-48 / 11) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-47 / 192) true)
                  (Tree.witness (-48 / 11) true))
                (Tree.witness (-1638027 / 6250000) true)))))
        (Tree.witness (-96 / 17) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (48 / 29) false)
        (Tree.witness (96 / 65) false))
      (Tree.split
        (Tree.witness (-43 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 35) true)
              (Tree.split
                (Tree.witness (32 / 21) false)
                (Tree.witness (-25 / 96) true)))
            (Tree.split
              (Tree.witness (-192 / 37) true)
              (Tree.witness (96 / 65) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-43 / 192) true)
                  (Tree.witness (13 / 48) false))
                (Tree.witness (-13 / 64) true))
              (Tree.split
                (Tree.witness (192 / 133) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 45) false)
                (Tree.witness (-96 / 17) true))
              (Tree.split
                (Tree.witness (192 / 127) false)
                (Tree.witness (-1638027 / 6250000) true))))))))

private theorem cover6LLLLLLL : Exterior false false true (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false false true (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 cover6LLLLLLLTree (by decide +kernel)

private def cover6LLLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (12 / 7) false)
        (Tree.witness (64 / 43) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-24 / 5) true)
            (Tree.witness (64 / 39) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-24 / 5) true)
              (Tree.split
                (Tree.witness (96 / 59) false)
                (Tree.split
                  (Tree.witness (-49 / 192) true)
                  (Tree.witness (-192 / 37) true))))
            (Tree.split
              (Tree.witness (-12 / 7) false)
              (Tree.split
                (Tree.witness (96 / 55) false)
                (Tree.witness (-64 / 35) false)))))
        (Tree.split
          (Tree.witness (-64 / 11) true)
          (Tree.split
            (Tree.witness (-96 / 17) true)
            (Tree.split
              (Tree.witness (-64 / 11) true)
              (Tree.split
                (Tree.witness (48 / 31) false)
                (Tree.witness (-192 / 31) true)))))))
    (Tree.split
      (Tree.witness (64 / 39) false)
      (Tree.split
        (Tree.split
          (Tree.witness (12 / 7) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (12 / 7) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (192 / 113) false)))
        (Tree.split
          (Tree.witness (3 / 2) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 125) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 37) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (48 / 31) false)))
                  (Tree.witness (-6) true)))
              (Tree.witness (64 / 43) false))
            (Tree.witness (192 / 127) false))))))

private theorem cover6LLLLLLR : Exterior false false true (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false false true (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 cover6LLLLLLRTree (by decide +kernel)


private theorem cover6LLLLLL : Exterior false false true (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover6LLLLLLL) (hr.symm ▸ cover6LLLLLLR)

private def cover6LLLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (21 / 64) false)
          (Tree.split
            (Tree.witness (25 / 64) false)
            (Tree.split
              (Tree.witness (31 / 96) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-15 / 64) true)
                    (Tree.witness (12 / 7) false))
                  (Tree.witness (5 / 16) false))
                (Tree.witness (61 / 192) false)))))
        (Tree.witness (59 / 192) false))
      (Tree.witness (29 / 96) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-49 / 192) true)
                (Tree.witness (67 / 192) false))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-43 / 192) true)
                (Tree.split
                  (Tree.witness (-64 / 15) true)
                  (Tree.witness (73 / 192) false)))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-7 / 32) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (61 / 192) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-1 / 4) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-47 / 192) true)
                    (Tree.witness (-192 / 115) false))
                  (Tree.split
                    (Tree.witness (19 / 64) false)
                    (Tree.witness (-64 / 37) false)))
                (Tree.witness (1 / 3) false))
              (Tree.witness (-24 / 13) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-49 / 192) true)
                (Tree.witness (19 / 64) false))
              (Tree.witness (-1638027 / 6250000) true)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (3 / 8) false)
            (Tree.split
              (Tree.witness (7 / 24) false)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (7 / 24) false))))
          (Tree.split
            (Tree.witness (-96 / 17) true)
            (Tree.split
              (Tree.witness (61 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 19) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (31 / 96) false)))))
        (Tree.witness (71 / 192) false))))

private theorem cover6LLLLLRLL : Exterior false false true (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false false true (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 cover6LLLLLRLLTree (by decide +kernel)

private def cover6LLLLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (55 / 192) false)
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 37) false)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (59 / 192) false)))
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.witness (13 / 48) false))
      (Tree.witness (7 / 24) false))
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (13 / 48) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-47 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.witness (29 / 96) false)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-43 / 192) true)
                    (Tree.witness (-192 / 29) true))
                  (Tree.witness (17 / 64) false))))
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (47 / 192) false))
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.witness (25 / 96) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15 / 64) false)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (23 / 96) false)))
            (Tree.split
              (Tree.witness (41 / 192) false)
              (Tree.witness (-1638027 / 6250000) true)))))))

private theorem cover6LLLLLRLR : Exterior false false true (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false false true (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 cover6LLLLLRLRTree (by decide +kernel)


private theorem cover6LLLLLRL : Exterior false false true (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover6LLLLLRLL) (hr.symm ▸ cover6LLLLLRLR)

private def cover6LLLLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 19) false)
            (Tree.split
              (Tree.witness (-192 / 115) false)
              (Tree.split
                (Tree.witness (192 / 119) false)
                (Tree.witness (37 / 96) false))))
          (Tree.witness (64 / 39) false))
        (Tree.witness (192 / 115) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (67 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 115) false)
                (Tree.split
                  (Tree.witness (59 / 192) false)
                  (Tree.witness (-91 / 96) true)))
              (Tree.witness (11 / 32) false)))
          (Tree.split
            (Tree.witness (21 / 64) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (59 / 192) false)
                  (Tree.witness (48 / 29) false))
                (Tree.witness (1 / 3) false))
              (Tree.witness (61 / 192) false))))
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 115) false)
            (Tree.witness (-192 / 113) false))
          (Tree.split
            (Tree.witness (192 / 109) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 55) false)
                (Tree.witness (-15 / 16) true))
              (Tree.witness (192 / 119) false))))))
    (Tree.split
      (Tree.split
        (Tree.witness (67 / 192) false)
        (Tree.witness (192 / 131) false))
      (Tree.witness (71 / 192) false)))

private theorem cover6LLLLLRRLL : Exterior false false true (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) :=
  check_sound false false true (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 cover6LLLLLRRLLTree (by decide +kernel)

private def cover6LLLLLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-96 / 55) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-47 / 192) true)
                (Tree.witness (-12 / 7) false))
              (Tree.split
                (Tree.witness (-49 / 192) true)
                (Tree.witness (-32 / 19) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (64 / 39) false)
                    (Tree.witness (-23 / 96) true))
                  (Tree.witness (192 / 121) false))
                (Tree.witness (192 / 119) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-16 / 9) false)
                  (Tree.witness (-15 / 64) true))
                (Tree.witness (-192 / 107) false))))
          (Tree.witness (-1 / 4) true)))
      (Tree.witness (-192 / 109) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-96 / 55) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-47 / 192) true)
                (Tree.witness (-192 / 113) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-61 / 64) true)
                  (Tree.witness (-25 / 96) true))
                (Tree.witness (-31 / 32) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-16 / 9) false)
                  (Tree.split
                    (Tree.witness (9 / 32) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-192 / 107) false))
              (Tree.split
                (Tree.witness (7 / 24) false)
                (Tree.witness (-192 / 103) false))))
          (Tree.witness (-24 / 13) false)))
      (Tree.witness (-192 / 109) false)))

private theorem cover6LLLLLRRLRL : Exterior false false true (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false false true (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 cover6LLLLLRRLRLTree (by decide +kernel)

private def cover6LLLLLRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 13) true)
              (Tree.witness (-32 / 17) false))
            (Tree.witness (1 / 3) false))
          (Tree.witness (-192 / 35) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 19) true)
                  (Tree.witness (192 / 127) false))
                (Tree.witness (192 / 125) false))
              (Tree.split
                (Tree.witness (5 / 16) false)
                (Tree.split
                  (Tree.witness (-192 / 103) false)
                  (Tree.witness (3 / 2) false))))
            (Tree.witness (5 / 16) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 35) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-24 / 13) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-192 / 103) false)))
            (Tree.witness (-32 / 5) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 37) false)
            (Tree.split
              (Tree.witness (-32 / 5) true)
              (Tree.witness (-48 / 25) false)))
          (Tree.witness (-24 / 13) false))
        (Tree.split
          (Tree.witness (64 / 45) false)
          (Tree.witness (-96 / 47) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (67 / 192) false)
          (Tree.witness (-192 / 97) false))
        (Tree.split
          (Tree.witness (31 / 96) false)
          (Tree.split
            (Tree.witness (-192 / 97) false)
            (Tree.witness (1 / 3) false))))
      (Tree.split
        (Tree.witness (-48 / 25) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 101) false)
            (Tree.witness (1 / 3) false))
          (Tree.witness (-96 / 49) false)))))

private theorem cover6LLLLLRRLRR : Exterior false false true (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound false false true (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 cover6LLLLLRRLRRTree (by decide +kernel)


private theorem cover6LLLLLRRLR : Exterior false false true (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover6LLLLLRRLRL) (hr.symm ▸ cover6LLLLLRRLRR)


private theorem cover6LLLLLRRL : Exterior false false true (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover6LLLLLRRLL) (hr.symm ▸ cover6LLLLLRRLR)

private def cover6LLLLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (12 / 7) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 37) false)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 113) false)
                (Tree.witness (17 / 64) false))
              (Tree.witness (7 / 24) false)))
          (Tree.witness (64 / 39) false))
        (Tree.witness (192 / 113) false)))
    (Tree.split
      (Tree.witness (192 / 125) false)
      (Tree.split
        (Tree.witness (55 / 192) false)
        (Tree.witness (32 / 21) false))))

private theorem cover6LLLLLRRRL : Exterior false false true (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) :=
  check_sound false false true (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 cover6LLLLLRRRLTree (by decide +kernel)

private def cover6LLLLLRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (48 / 29) false)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (96 / 59) false))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (32 / 19) false)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (192 / 119) false)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-64 / 35) false)))))
        (Tree.split
          (Tree.witness (32 / 19) false)
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-25 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (64 / 39) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (49 / 192) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-1638027 / 6250000) true)))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 55) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (192 / 113) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-63 / 64) true)
                  (Tree.witness (-47 / 192) true))
                (Tree.witness (-191 / 192) true)))
            (Tree.split
              (Tree.witness (192 / 119) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (64 / 39) false)
                    (Tree.witness (-64 / 35) false))
                  (Tree.witness (192 / 121) false))
                (Tree.witness (8 / 5) false))))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-1) true))
            (Tree.split
              (Tree.witness (-192 / 103) false)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-1) true)))))
        (Tree.split
          (Tree.witness (8 / 5) false)
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover6LLLLLRRRRL : Exterior false false true (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false false true (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 cover6LLLLLRRRRLTree (by decide +kernel)

private def cover6LLLLLRRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (96 / 65) false)
          (Tree.witness (7 / 24) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 41) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 29) true)
              (Tree.witness (64 / 47) false))
            (Tree.split
              (Tree.witness (19 / 64) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (7 / 24) false)
                  (Tree.witness (-192 / 29) true))
                (Tree.split
                  (Tree.witness (9 / 32) false)
                  (Tree.witness (-7 / 24) true)))))))
      (Tree.split
        (Tree.witness (3 / 2) false)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (64 / 45) false)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (64 / 45) false))))))
    (Tree.split
      (Tree.split
        (Tree.witness (32 / 21) false)
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 125) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-32 / 17) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-64 / 33) false)))
          (Tree.witness (64 / 47) false)))
      (Tree.witness (96 / 65) false)))

private theorem cover6LLLLLRRRRRL : Exterior false false true (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound false false true (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 cover6LLLLLRRRRRLTree (by decide +kernel)

private def cover6LLLLLRRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (7 / 24) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-2) false)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (49 / 192) false)
              (Tree.split
                (Tree.witness (19 / 64) false)
                (Tree.split
                  (Tree.witness (23 / 96) false)
                  (Tree.witness (-31 / 96) true))))
            (Tree.witness (1 / 4) false))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-61 / 192) true)
            (Tree.witness (7 / 32) false))
          (Tree.witness (43 / 192) false))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-31 / 96) true)
            (Tree.witness (5 / 24) false)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (48 / 31) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (53 / 192) false)
                  (Tree.witness (-64 / 33) false))
                (Tree.witness (192 / 125) false))
              (Tree.witness (192 / 125) false)))
          (Tree.witness (48 / 35) false))
        (Tree.split
          (Tree.witness (-96 / 47) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 31) false)
                (Tree.split
                  (Tree.witness (192 / 133) false)
                  (Tree.witness (-192 / 89) false)))
              (Tree.witness (-192 / 91) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 31) false)
                (Tree.split
                  (Tree.witness (47 / 192) false)
                  (Tree.witness (-32 / 15) false)))
              (Tree.witness (-48 / 23) false)))))
      (Tree.split
        (Tree.witness (64 / 43) false)
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 65) false)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 125) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.witness (24 / 17) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (11 / 48) false)
                  (Tree.witness (-21 / 64) true))
                (Tree.witness (-23 / 64) true))
              (Tree.witness (192 / 137) false)))))))

private theorem cover6LLLLLRRRRRR : Exterior false false true (⟨(-1 / 4), (0), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound false false true (⟨(-1 / 4), (0), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 cover6LLLLLRRRRRRTree (by decide +kernel)


private theorem cover6LLLLLRRRRR : Exterior false false true (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 = (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 = (⟨(-1 / 4), (0), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 (hl.symm ▸ cover6LLLLLRRRRRL) (hr.symm ▸ cover6LLLLLRRRRRR)


private theorem cover6LLLLLRRRR : Exterior false false true (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover6LLLLLRRRRL) (hr.symm ▸ cover6LLLLLRRRRR)


private theorem cover6LLLLLRRR : Exterior false false true (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover6LLLLLRRRL) (hr.symm ▸ cover6LLLLLRRRR)


private theorem cover6LLLLLRR : Exterior false false true (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover6LLLLLRRL) (hr.symm ▸ cover6LLLLLRRR)


private theorem cover6LLLLLR : Exterior false false true (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover6LLLLLRL) (hr.symm ▸ cover6LLLLLRR)


private theorem cover6LLLLL : Exterior false false true (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover6LLLLLL) (hr.symm ▸ cover6LLLLLR)

private def cover6LLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (55 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 23) true)
            (Tree.witness (1 / 3) false))
          (Tree.witness (17 / 64) false)))
      (Tree.split
        (Tree.witness (13 / 48) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (7 / 24) false)
                (Tree.witness (96 / 77) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (13 / 48) false)
                  (Tree.witness (-64 / 9) true))
                (Tree.witness (64 / 49) false)))
            (Tree.split
              (Tree.witness (25 / 96) false)
              (Tree.split
                (Tree.witness (9 / 32) false)
                (Tree.witness (96 / 79) false))))
          (Tree.witness (7 / 32) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (48 / 37) false)
            (Tree.witness (11 / 32) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-1 / 24) true)
              (Tree.witness (-192 / 5) true))
            (Tree.witness (53 / 192) false)))
        (Tree.split
          (Tree.witness (-192 / 19) true)
          (Tree.split
            (Tree.witness (-12) true)
            (Tree.split
              (Tree.witness (53 / 192) false)
              (Tree.witness (-192 / 11) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 45) false)
          (Tree.witness (13 / 48) false))
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 25) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (53 / 192) false)
                  (Tree.witness (-192 / 23) true))
                (Tree.witness (96 / 73) false))
              (Tree.witness (96 / 73) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (23 / 96) false)
              (Tree.witness (96 / 77) false))
            (Tree.split
              (Tree.witness (7 / 32) false)
              (Tree.witness (64 / 55) false)))))))

private theorem cover6LLLLRL : Exterior false false true (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false false true (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 cover6LLLLRLTree (by decide +kernel)

private def cover6LLLLRRTree : Tree :=
  (Tree.split
    (Tree.witness (9 / 32) false)
    (Tree.split
      (Tree.split
        (Tree.witness (29 / 96) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 11) true)
                (Tree.witness (59 / 192) false))
              (Tree.split
                (Tree.witness (-32 / 3) true)
                (Tree.split
                  (Tree.witness (5 / 16) false)
                  (Tree.witness (-192 / 19) true))))
            (Tree.split
              (Tree.witness (53 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (55 / 192) false)
                  (Tree.split
                    (Tree.witness (-2) false)
                    (Tree.witness (53 / 192) false)))
                (Tree.split
                  (Tree.witness (17 / 64) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (53 / 192) false)
                        (Tree.witness (-48 / 23) false))
                      (Tree.witness (7 / 24) false))
                    (Tree.witness (1 / 4) false))))))
          (Tree.split
            (Tree.split
              (Tree.witness (15 / 64) false)
              (Tree.split
                (Tree.witness (-24) true)
                (Tree.witness (49 / 192) false)))
            (Tree.witness (15 / 64) false))))
      (Tree.split
        (Tree.witness (7 / 24) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (53 / 192) false)
                (Tree.split
                  (Tree.witness (11 / 48) false)
                  (Tree.split
                    (Tree.witness (64 / 51) false)
                    (Tree.witness (13 / 64) false))))
              (Tree.split
                (Tree.split
                  (Tree.witness (7 / 24) false)
                  (Tree.split
                    (Tree.witness (24 / 19) false)
                    (Tree.witness (9 / 32) false)))
                (Tree.witness (96 / 73) false)))
            (Tree.split
              (Tree.witness (43 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (47 / 192) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (1 / 4) false)
                        (Tree.witness (64 / 51) false))
                      (Tree.witness (49 / 192) false))
                    (Tree.witness (43 / 192) false)))
                (Tree.split
                  (Tree.witness (11 / 48) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (4 / 3) false)
                      (Tree.witness (11 / 48) false))
                    (Tree.witness (19 / 96) false))))))
          (Tree.witness (43 / 192) false)))))

private theorem cover6LLLLRR : Exterior false false true (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false false true (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 cover6LLLLRRTree (by decide +kernel)


private theorem cover6LLLLR : Exterior false false true (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover6LLLLRL) (hr.symm ▸ cover6LLLLRR)


private theorem cover6LLLL : Exterior false false true (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover6LLLLL) (hr.symm ▸ cover6LLLLR)

public theorem cover6LLLL_checked : Exterior false false true (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) := cover6LLLL

end CFM.Six.PhaseCover
