module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover3LRLRLTree : Tree :=
  (Tree.witness (5 / 6) false)

private theorem cover3LRLRL : Exterior true false false (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true false false (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 cover3LRLRLTree (by decide +kernel)

private def cover3LRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (43 / 48) false)
        (Tree.witness (37 / 48) false))
      (Tree.split
        (Tree.split
          (Tree.witness (139 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (49 / 64) false)
                    (Tree.split
                      (Tree.witness (-64 / 15) true)
                      (Tree.split
                        (Tree.witness (-4) true)
                        (Tree.witness (37 / 48) false))))
                  (Tree.witness (35 / 48) false))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-24 / 5) true)
                      (Tree.witness (47 / 64) false))
                    (Tree.witness (-64 / 15) true))
                  (Tree.witness (133 / 192) false)))
              (Tree.witness (143 / 192) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (143 / 192) false)
                    (Tree.split
                      (Tree.witness (79 / 96) false)
                      (Tree.split
                        (Tree.witness (-32 / 19) false)
                        (Tree.witness (3 / 4) false))))
                  (Tree.witness (17 / 24) false))
                (Tree.split
                  (Tree.witness (-192 / 119) false)
                  (Tree.witness (2 / 3) false)))
              (Tree.witness (139 / 192) false))))
        (Tree.witness (43 / 64) false)))
    (Tree.witness (3 / 4) false))

private theorem cover3LRLRRL : Exterior true false false (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 cover3LRLRRLTree (by decide +kernel)

private def cover3LRLRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (151 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.witness (13 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (73 / 96) false)
                (Tree.split
                  (Tree.witness (37 / 48) false)
                  (Tree.witness (3 / 64) false)))
              (Tree.witness (13 / 192) false)))
          (Tree.witness (37 / 48) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (163 / 192) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (27 / 32) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.witness (-96 / 59) false)
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.witness (13 / 16) false))
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (55 / 64) false))))
              (Tree.witness (19 / 24) false)))
          (Tree.witness (53 / 64) false))
        (Tree.split
          (Tree.split
            (Tree.witness (5 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (7 / 192) false)
                    (Tree.witness (13 / 16) false))
                  (Tree.witness (5 / 192) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-31 / 96) true)
                    (Tree.split
                      (Tree.witness (-29 / 96) true)
                      (Tree.split
                        (Tree.witness (-32 / 19) false)
                        (Tree.witness (-31 / 96) true))))
                  (Tree.witness (1 / 48) false)))
              (Tree.witness (1 / 192) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (175 / 192) false)
                (Tree.split
                  (Tree.witness (85 / 96) false)
                  (Tree.split
                    (Tree.witness (1 / 96) false)
                    (Tree.witness (43 / 48) false))))
              (Tree.witness (1 / 64) false))
            (Tree.split
              (Tree.split
                (Tree.witness (155 / 192) false)
                (Tree.split
                  (Tree.witness (5 / 6) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (1 / 32) false)
                      (Tree.split
                        (Tree.witness (-11 / 12) true)
                        (Tree.witness (1 / 192) false)))
                    (Tree.witness (53 / 64) false))))
              (Tree.witness (73 / 96) false))))))
    (Tree.split
      (Tree.witness (17 / 24) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-65 / 192) true)
          (Tree.witness (131 / 192) false))
        (Tree.witness (1 / 192) false))))

private theorem cover3LRLRRRLL : Exterior true false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 3 cover3LRLRRRLLTree (by decide +kernel)

private def cover3LRLRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (137 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.witness (149 / 192) false)
            (Tree.split
              (Tree.witness (-27 / 32) true)
              (Tree.witness (131 / 192) false)))
          (Tree.witness (17 / 24) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (49 / 64) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-64 / 39) false)
                    (Tree.witness (73 / 96) false))
                  (Tree.witness (-192 / 115) false)))
              (Tree.witness (45 / 64) false))
            (Tree.split
              (Tree.witness (-96 / 61) false)
              (Tree.witness (21 / 32) false)))
          (Tree.witness (35 / 48) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-48 / 31) false)
                        (Tree.witness (1 / 32) false))
                      (Tree.witness (-64 / 41) false))
                    (Tree.witness (3 / 4) false))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (1 / 32) false)
                      (Tree.witness (-192 / 119) false))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-89 / 96) true)
                        (Tree.witness (1 / 48) false))
                      (Tree.witness (-179 / 192) true))))
                (Tree.split
                  (Tree.witness (-192 / 113) false)
                  (Tree.split
                    (Tree.witness (-192 / 113) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-48 / 29) false)
                        (Tree.witness (1 / 96) false))
                      (Tree.witness (-48 / 29) false)))))
              (Tree.split
                (Tree.witness (23 / 32) false)
                (Tree.split
                  (Tree.witness (145 / 192) false)
                  (Tree.witness (1 / 192) false))))
            (Tree.split
              (Tree.witness (-192 / 119) false)
              (Tree.split
                (Tree.witness (2 / 3) false)
                (Tree.witness (-192 / 107) false))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (143 / 192) false)
                (Tree.split
                  (Tree.witness (37 / 48) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-31 / 32) true)
                        (Tree.witness (145 / 192) false))
                      (Tree.witness (-187 / 192) true))
                    (Tree.witness (-47 / 48) true))))
              (Tree.witness (133 / 192) false))
            (Tree.split
              (Tree.witness (-23 / 24) true)
              (Tree.witness (125 / 192) false))))))
    (Tree.witness (65 / 96) false))

private theorem cover3LRLRRRLR : Exterior true false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 cover3LRLRRRLRTree (by decide +kernel)


private theorem cover3LRLRRRL : Exterior true false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover3LRLRRRLL) (hr.symm ▸ cover3LRLRRRLR)

private def cover3LRLRRRRTree : Tree :=
  (Tree.witness (157 / 192) false)

private theorem cover3LRLRRRR : Exterior true false false (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 cover3LRLRRRRTree (by decide +kernel)


private theorem cover3LRLRRR : Exterior true false false (⟨(-1 / 2), (0), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (0), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover3LRLRRRL) (hr.symm ▸ cover3LRLRRRR)


private theorem cover3LRLRR : Exterior true false false (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(-1 / 2), (0), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover3LRLRRL) (hr.symm ▸ cover3LRLRRR)


private theorem cover3LRLR : Exterior true false false (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover3LRLRL) (hr.symm ▸ cover3LRLRR)

public theorem cover3LRLR_checked : Exterior true false false (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (-1), (1)⟩ : Box) := cover3LRLR
private def cover5LLRRRRLLLLRRRRRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRLLLLRRRRR : Exterior false true false (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) 0 cover5LLRRRRLLLLRRRRRTree (by decide +kernel)

public theorem cover5LLRRRRLLLLRRRRR_checked : Exterior false true false (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) := cover5LLRRRRLLLLRRRRR
private def cover5LLRRRRLLLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRLLLR : Exterior false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 0 cover5LLRRRRLLLRTree (by decide +kernel)

public theorem cover5LLRRRRLLLR_checked : Exterior false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := cover5LLRRRRLLLR
private def cover5LLRRRRLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 29) true)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (-50000000 / 18699419) true))
      (Tree.witness (-50000000 / 18699419) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 85) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-5 / 12) true)
                  (Tree.witness (-192 / 83) true))
                (Tree.witness (-64 / 27) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-43 / 96) true)
                  (Tree.witness (-192 / 85) true))
                (Tree.witness (-16 / 7) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-91 / 192) true)
                  (Tree.split
                    (Tree.witness (-16 / 7) true)
                    (Tree.witness (-19 / 48) true)))
                (Tree.witness (-23 / 48) true))))
          (Tree.witness (-73 / 192) true))
        (Tree.split
          (Tree.witness (-64 / 27) true)
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-50000000 / 18699419) true))))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 57) false)
            (Tree.witness (-23 / 48) true))
          (Tree.witness (-79 / 192) true))
        (Tree.witness (-50000000 / 18699419) true))))

private theorem cover5LLRRRRLRLLL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-1 / 4), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 cover5LLRRRRLRLLLTree (by decide +kernel)

private def cover5LLRRRRLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-16 / 7) true)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (-50000000 / 18699419) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 43) true)
          (Tree.witness (-11 / 24) true))
        (Tree.witness (-50000000 / 18699419) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-79 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 83) true)
                    (Tree.split
                      (Tree.witness (-192 / 79) true)
                      (Tree.split
                        (Tree.witness (-50000000 / 18699419) true)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-49 / 96) true)
                            (Tree.witness (-192 / 79) true))
                          (Tree.witness (-13 / 24) true)))))
                  (Tree.witness (-192 / 79) true))
                (Tree.witness (-64 / 27) true)))
            (Tree.split
              (Tree.witness (-192 / 83) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-64 / 27) true)
                        (Tree.witness (-101 / 192) true))
                      (Tree.witness (-25 / 48) true)))
                  (Tree.witness (-32 / 13) true))
                (Tree.witness (-64 / 27) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-89 / 192) true)
                  (Tree.witness (-50000000 / 18699419) true))))
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-29 / 64) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-65 / 192) true)
                      (Tree.split
                        (Tree.witness (-50000000 / 18699419) true)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-79 / 192) true)
                            (Tree.split
                              (Tree.witness (-64 / 25) true)
                              (Tree.witness (-1638027 / 6250000) true)))
                          (Tree.witness (-50000000 / 18699419) true))))
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.split
                  (Tree.witness (-49 / 96) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.witness (-85 / 192) true))))))))
      (Tree.split
        (Tree.witness (-49 / 96) true)
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (-49 / 96) true)))))))

private theorem cover5LLRRRRLRLLR : Exterior false true false (⟨(-1 / 4), (0), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (0), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 cover5LLRRRRLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRLRLL : Exterior false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 2), (-1 / 4), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 4), (0), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRLRLLL) (hr.symm ▸ cover5LLRRRRLRLLR)

private def cover5LLRRRRLRLRTree : Tree :=
  (Tree.witness (-17 / 48) true)

private theorem cover5LLRRRRLRLR : Exterior false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 0 cover5LLRRRRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRLRL : Exterior false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRLRLL) (hr.symm ▸ cover5LLRRRRLRLR)

private def cover5LLRRRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 18699419) true)
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 25) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.witness (-50000000 / 18699419) true)))
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-50000000 / 18699419) true)
                          (Tree.split
                            (Tree.witness (-50000000 / 18699419) true)
                            (Tree.split
                              (Tree.split
                                (Tree.split
                                  (Tree.witness (15679283 / 100000000) false)
                                  (Tree.witness (-1638027 / 6250000) true))
                                (Tree.witness (-50000000 / 18699419) true))
                              (Tree.witness (-50000000 / 18699419) true))))
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.split
                        (Tree.witness (-50000000 / 18699419) true)
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.witness (-50000000 / 18699419) true)))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.witness (1 / 6) false)
                    (Tree.witness (-50000000 / 18699419) true)))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.split
                (Tree.witness (-64 / 23) true)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (-192 / 71) true))))))
          (Tree.witness (-50000000 / 18699419) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (-48 / 17) true)))
      (Tree.witness (-21 / 64) true)))

private theorem cover5LLRRRRLRR : Exterior false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1)⟩ : Box) 4 cover5LLRRRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRLR : Exterior false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRLRL) (hr.symm ▸ cover5LLRRRRLRR)

public theorem cover5LLRRRRLR_checked : Exterior false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) := cover5LLRRRRLR
private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRLTree : Tree :=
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
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (3 / 16), (7 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (3 / 16), (7 / 32)⟩ : Box) 0 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRLTree (by decide +kernel)

public theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRL_checked : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (3 / 16), (7 / 32)⟩ : Box) := cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRL
private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRLLLTree : Tree :=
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

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRLLL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (31 / 64), (63 / 128), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (31 / 64), (63 / 128), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 3 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRLLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (24 / 5) true)
          (Tree.witness (-50000000 / 18699419) true))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (24 / 5) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (24 / 5) true)))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (-192 / 73) true))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.witness (24 / 5) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-50000000 / 18699419) true))
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true))))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRLLRL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (17 / 32), (69 / 128), (15 / 64), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (17 / 32), (69 / 128), (15 / 64), (1 / 4)⟩ : Box) 4 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRLLRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRLLRRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-192 / 73) true)
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.witness (-192 / 73) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (25000000 / 5300587) true)))))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRLLRRLL : Exterior false true false (⟨(-3 / 16), (-47 / 256), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (69 / 128), (35 / 64), (15 / 64), (31 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-47 / 256), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (69 / 128), (35 / 64), (15 / 64), (31 / 128)⟩ : Box) 1 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRLLRRLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRLLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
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
              (Tree.witness (24 / 5) true)
              (Tree.witness (-192 / 73) true))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 73) true)
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-50000000 / 18699419) true))))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.witness (-50000000 / 18699419) true))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRLLRRLRL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-13 / 32), (-103 / 256), (63 / 128), (1 / 2), (69 / 128), (35 / 64), (15 / 64), (31 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-13 / 32), (-103 / 256), (63 / 128), (1 / 2), (69 / 128), (35 / 64), (15 / 64), (31 / 128)⟩ : Box) 2 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRLLRRLRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRLLRRLRRLTree : Tree :=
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
                (Tree.witness (-192 / 73) true)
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
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-192 / 73) true))
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (24 / 5) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (25000000 / 5300587) true))))))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRLLRRLRRL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-103 / 256), (-51 / 128), (63 / 128), (127 / 256), (69 / 128), (35 / 64), (15 / 64), (31 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-103 / 256), (-51 / 128), (63 / 128), (127 / 256), (69 / 128), (35 / 64), (15 / 64), (31 / 128)⟩ : Box) 3 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRLLRRLRRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRLLRRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.witness (24 / 5) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (24 / 5) true)
              (Tree.split
                (Tree.witness (-192 / 73) true)
                (Tree.witness (24 / 5) true)))
            (Tree.witness (-50000000 / 18699419) true))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-50000000 / 18699419) true))
          (Tree.witness (25000000 / 5300587) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.witness (24 / 5) true)
            (Tree.witness (-50000000 / 18699419) true)))
        (Tree.split
          (Tree.witness (-192 / 73) true)
          (Tree.split
            (Tree.split
              (Tree.witness (24 / 5) true)
              (Tree.split
                (Tree.witness (-29 / 48) true)
                (Tree.witness (24 / 5) true)))
            (Tree.split
              (Tree.witness (-29 / 48) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-192 / 73) true)
                  (Tree.witness (-60607241 / 100000000) true)))))))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-50000000 / 18699419) true))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-8 / 3) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (25000000 / 5300587) true))))))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRLLRRLRRR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-103 / 256), (-51 / 128), (127 / 256), (1 / 2), (69 / 128), (35 / 64), (15 / 64), (31 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-103 / 256), (-51 / 128), (127 / 256), (1 / 2), (69 / 128), (35 / 64), (15 / 64), (31 / 128)⟩ : Box) 3 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRLLRRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRLLRRLRR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-103 / 256), (-51 / 128), (63 / 128), (1 / 2), (69 / 128), (35 / 64), (15 / 64), (31 / 128)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-103 / 256), (-51 / 128), (63 / 128), (1 / 2), (69 / 128), (35 / 64), (15 / 64), (31 / 128)⟩ : Box) 2 = (⟨(-47 / 256), (-23 / 128), (-103 / 256), (-51 / 128), (63 / 128), (127 / 256), (69 / 128), (35 / 64), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-103 / 256), (-51 / 128), (63 / 128), (1 / 2), (69 / 128), (35 / 64), (15 / 64), (31 / 128)⟩ : Box) 2 = (⟨(-47 / 256), (-23 / 128), (-103 / 256), (-51 / 128), (127 / 256), (1 / 2), (69 / 128), (35 / 64), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-103 / 256), (-51 / 128), (63 / 128), (1 / 2), (69 / 128), (35 / 64), (15 / 64), (31 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRLLRRLRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRLLRRLRRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRLLRRLR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (69 / 128), (35 / 64), (15 / 64), (31 / 128)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (69 / 128), (35 / 64), (15 / 64), (31 / 128)⟩ : Box) 1 = (⟨(-47 / 256), (-23 / 128), (-13 / 32), (-103 / 256), (63 / 128), (1 / 2), (69 / 128), (35 / 64), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (69 / 128), (35 / 64), (15 / 64), (31 / 128)⟩ : Box) 1 = (⟨(-47 / 256), (-23 / 128), (-103 / 256), (-51 / 128), (63 / 128), (1 / 2), (69 / 128), (35 / 64), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (69 / 128), (35 / 64), (15 / 64), (31 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRLLRRLRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRLLRRLRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRLLRRL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (69 / 128), (35 / 64), (15 / 64), (31 / 128)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (69 / 128), (35 / 64), (15 / 64), (31 / 128)⟩ : Box) 0 = (⟨(-3 / 16), (-47 / 256), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (69 / 128), (35 / 64), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (69 / 128), (35 / 64), (15 / 64), (31 / 128)⟩ : Box) 0 = (⟨(-47 / 256), (-23 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (69 / 128), (35 / 64), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (69 / 128), (35 / 64), (15 / 64), (31 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRLLRRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRLLRRLR)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRLLRRRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRLLRRR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (69 / 128), (35 / 64), (31 / 128), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (69 / 128), (35 / 64), (31 / 128), (1 / 4)⟩ : Box) 0 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRLLRR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (69 / 128), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (69 / 128), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (69 / 128), (35 / 64), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (69 / 128), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (69 / 128), (35 / 64), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (69 / 128), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRLLRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRLLRRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRLLR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 3 = (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (17 / 32), (69 / 128), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 3 = (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (69 / 128), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRLLRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRLLRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRLL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 2 = (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (31 / 64), (63 / 128), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 2 = (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRLLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRLLR)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRLRTree : Tree :=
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
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.witness (-60607241 / 100000000) true))
                      (Tree.witness (25000000 / 5300587) true)))
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRLR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 2 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 1 = (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 1 = (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRLR)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (24 / 5) true)
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (24 / 5) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
      (Tree.split
        (Tree.split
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
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.witness (24 / 5) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (24 / 5) true)
              (Tree.witness (15679283 / 100000000) false)))))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRRLL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (31 / 64), (63 / 128), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (31 / 64), (63 / 128), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 3 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRRLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRRLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-192 / 73) true))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-29 / 48) true)
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.witness (24 / 5) true)))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-192 / 73) true))
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (24 / 5) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (24 / 5) true)
                      (Tree.witness (-115 / 192) true))
                    (Tree.witness (25000000 / 5300587) true)))))
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-115 / 192) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-192 / 73) true)))
              (Tree.split
                (Tree.witness (24 / 5) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-115 / 192) true)))))))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (-115 / 192) true))
            (Tree.witness (-115 / 192) true))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 73) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.witness (-29 / 48) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-115 / 192) true))
              (Tree.witness (25000000 / 5300587) true)))))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRRLRLLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (17 / 32), (69 / 128), (15 / 64), (31 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (17 / 32), (69 / 128), (15 / 64), (31 / 128)⟩ : Box) 1 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRRLRLLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRRLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (24 / 5) true)
                  (Tree.split
                    (Tree.witness (-29 / 48) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-115 / 192) true))
              (Tree.witness (-115 / 192) true))
            (Tree.witness (-115 / 192) true))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.split
                (Tree.split
                  (Tree.witness (24 / 5) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (15679283 / 100000000) false))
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
                (Tree.witness (-115 / 192) true)))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-115 / 192) true))))))
    (Tree.split
      (Tree.split
        (Tree.witness (24 / 5) true)
        (Tree.split
          (Tree.witness (-29 / 48) true)
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (-115 / 192) true)))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRRLRLLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (17 / 32), (69 / 128), (15 / 64), (31 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (17 / 32), (69 / 128), (15 / 64), (31 / 128)⟩ : Box) 1 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRRLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRRLRLL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (17 / 32), (69 / 128), (15 / 64), (31 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (17 / 32), (69 / 128), (15 / 64), (31 / 128)⟩ : Box) 0 = (⟨(-23 / 128), (-45 / 256), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (17 / 32), (69 / 128), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (17 / 32), (69 / 128), (15 / 64), (31 / 128)⟩ : Box) 0 = (⟨(-45 / 256), (-11 / 64), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (17 / 32), (69 / 128), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (17 / 32), (69 / 128), (15 / 64), (31 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRRLRLLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRRLRLLR)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRRLRLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRRLRLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (17 / 32), (69 / 128), (31 / 128), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (17 / 32), (69 / 128), (31 / 128), (1 / 4)⟩ : Box) 0 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRRLRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (17 / 32), (69 / 128), (15 / 64), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (17 / 32), (69 / 128), (15 / 64), (1 / 4)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (17 / 32), (69 / 128), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (17 / 32), (69 / 128), (15 / 64), (1 / 4)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (17 / 32), (69 / 128), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (17 / 32), (69 / 128), (15 / 64), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRRLRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRRLRLR)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRRLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-50000000 / 18699419) true))
            (Tree.split
              (Tree.split
                (Tree.witness (24 / 5) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) true)
                      (Tree.witness (24 / 5) true))
                    (Tree.split
                      (Tree.witness (-192 / 73) true)
                      (Tree.witness (-29 / 48) true)))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 73) true)
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-1638027 / 6250000) true)))))
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-192 / 73) true))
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
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-115 / 192) true))))
                (Tree.witness (15679283 / 100000000) false)))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 73) true)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (15679283 / 100000000) false))))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 73) true)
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
              (Tree.witness (-50000000 / 18699419) true))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-50000000 / 18699419) true))))
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRRLRRLLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-13 / 32), (-103 / 256), (63 / 128), (1 / 2), (69 / 128), (35 / 64), (15 / 64), (31 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-13 / 32), (-103 / 256), (63 / 128), (1 / 2), (69 / 128), (35 / 64), (15 / 64), (31 / 128)⟩ : Box) 2 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRRLRRLLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRRLRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (24 / 5) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.witness (24 / 5) true)
            (Tree.split
              (Tree.witness (-115 / 192) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (24 / 5) true))))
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
                (Tree.witness (24 / 5) true))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (24 / 5) true))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.witness (24 / 5) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (25000000 / 5300587) true)))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRRLRRLLRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-103 / 256), (-51 / 128), (63 / 128), (127 / 256), (69 / 128), (35 / 64), (15 / 64), (31 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-103 / 256), (-51 / 128), (63 / 128), (127 / 256), (69 / 128), (35 / 64), (15 / 64), (31 / 128)⟩ : Box) 3 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRRLRRLLRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRRLRRLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-115 / 192) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 73) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (-29 / 48) true))))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (24 / 5) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 73) true)
                (Tree.witness (-29 / 48) true))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-192 / 73) true)
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (24 / 5) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (-115 / 192) true))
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
          (Tree.witness (-29 / 48) true)))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRRLRRLLRRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-103 / 256), (-51 / 128), (127 / 256), (1 / 2), (69 / 128), (139 / 256), (15 / 64), (31 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-103 / 256), (-51 / 128), (127 / 256), (1 / 2), (69 / 128), (139 / 256), (15 / 64), (31 / 128)⟩ : Box) 4 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRRLRRLLRRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRRLRRLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-50000000 / 18699419) true))
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-50000000 / 18699419) true)))
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (-29 / 48) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.witness (-29 / 48) true))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRRLRRLLRRRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-103 / 256), (-51 / 128), (127 / 256), (1 / 2), (139 / 256), (35 / 64), (15 / 64), (61 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-103 / 256), (-51 / 128), (127 / 256), (1 / 2), (139 / 256), (35 / 64), (15 / 64), (61 / 256)⟩ : Box) 0 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRRLRRLLRRRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRRLRRLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (24 / 5) true)))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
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
            (Tree.witness (-115 / 192) true)
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-8 / 3) true)
                (Tree.witness (-29 / 48) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (25000000 / 5300587) true)))))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-29 / 48) true)))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-29 / 48) true)))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-29 / 48) true)
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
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
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (-29 / 48) true)))))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRRLRRLLRRRR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-103 / 256), (-51 / 128), (127 / 256), (1 / 2), (139 / 256), (35 / 64), (61 / 256), (31 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-103 / 256), (-51 / 128), (127 / 256), (1 / 2), (139 / 256), (35 / 64), (61 / 256), (31 / 128)⟩ : Box) 0 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRRLRRLLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRRLRRLLRRR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-103 / 256), (-51 / 128), (127 / 256), (1 / 2), (139 / 256), (35 / 64), (15 / 64), (31 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-103 / 256), (-51 / 128), (127 / 256), (1 / 2), (139 / 256), (35 / 64), (15 / 64), (31 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-103 / 256), (-51 / 128), (127 / 256), (1 / 2), (139 / 256), (35 / 64), (15 / 64), (61 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-103 / 256), (-51 / 128), (127 / 256), (1 / 2), (139 / 256), (35 / 64), (15 / 64), (31 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-103 / 256), (-51 / 128), (127 / 256), (1 / 2), (139 / 256), (35 / 64), (61 / 256), (31 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-103 / 256), (-51 / 128), (127 / 256), (1 / 2), (139 / 256), (35 / 64), (15 / 64), (31 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRRLRRLLRRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRRLRRLLRRRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRRLRRLLRR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-103 / 256), (-51 / 128), (127 / 256), (1 / 2), (69 / 128), (35 / 64), (15 / 64), (31 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-103 / 256), (-51 / 128), (127 / 256), (1 / 2), (69 / 128), (35 / 64), (15 / 64), (31 / 128)⟩ : Box) 3 = (⟨(-23 / 128), (-45 / 256), (-103 / 256), (-51 / 128), (127 / 256), (1 / 2), (69 / 128), (139 / 256), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-103 / 256), (-51 / 128), (127 / 256), (1 / 2), (69 / 128), (35 / 64), (15 / 64), (31 / 128)⟩ : Box) 3 = (⟨(-23 / 128), (-45 / 256), (-103 / 256), (-51 / 128), (127 / 256), (1 / 2), (139 / 256), (35 / 64), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-103 / 256), (-51 / 128), (127 / 256), (1 / 2), (69 / 128), (35 / 64), (15 / 64), (31 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRRLRRLLRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRRLRRLLRRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRRLRRLLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-103 / 256), (-51 / 128), (63 / 128), (1 / 2), (69 / 128), (35 / 64), (15 / 64), (31 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-103 / 256), (-51 / 128), (63 / 128), (1 / 2), (69 / 128), (35 / 64), (15 / 64), (31 / 128)⟩ : Box) 2 = (⟨(-23 / 128), (-45 / 256), (-103 / 256), (-51 / 128), (63 / 128), (127 / 256), (69 / 128), (35 / 64), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-103 / 256), (-51 / 128), (63 / 128), (1 / 2), (69 / 128), (35 / 64), (15 / 64), (31 / 128)⟩ : Box) 2 = (⟨(-23 / 128), (-45 / 256), (-103 / 256), (-51 / 128), (127 / 256), (1 / 2), (69 / 128), (35 / 64), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-103 / 256), (-51 / 128), (63 / 128), (1 / 2), (69 / 128), (35 / 64), (15 / 64), (31 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRRLRRLLRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRRLRRLLRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRRLRRLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (69 / 128), (35 / 64), (15 / 64), (31 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (69 / 128), (35 / 64), (15 / 64), (31 / 128)⟩ : Box) 1 = (⟨(-23 / 128), (-45 / 256), (-13 / 32), (-103 / 256), (63 / 128), (1 / 2), (69 / 128), (35 / 64), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (69 / 128), (35 / 64), (15 / 64), (31 / 128)⟩ : Box) 1 = (⟨(-23 / 128), (-45 / 256), (-103 / 256), (-51 / 128), (63 / 128), (1 / 2), (69 / 128), (35 / 64), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (69 / 128), (35 / 64), (15 / 64), (31 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRRLRRLLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRRLRRLLR)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRRLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-115 / 192) true)
          (Tree.split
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
                    (Tree.witness (-1638027 / 6250000) true)))))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-60607241 / 100000000) true)))))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (15679283 / 100000000) false))))
            (Tree.witness (15679283 / 100000000) false)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (24 / 5) true)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (24 / 5) true)
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.witness (15679283 / 100000000) false))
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
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-29 / 48) true))
            (Tree.witness (-60607241 / 100000000) true)))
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
                (Tree.split
                  (Tree.witness (-115 / 192) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (15679283 / 100000000) false))))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRRLRRLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (69 / 128), (35 / 64), (15 / 64), (31 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (69 / 128), (35 / 64), (15 / 64), (31 / 128)⟩ : Box) 1 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRRLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRRLRRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (69 / 128), (35 / 64), (15 / 64), (31 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (69 / 128), (35 / 64), (15 / 64), (31 / 128)⟩ : Box) 0 = (⟨(-23 / 128), (-45 / 256), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (69 / 128), (35 / 64), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (69 / 128), (35 / 64), (15 / 64), (31 / 128)⟩ : Box) 0 = (⟨(-45 / 256), (-11 / 64), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (69 / 128), (35 / 64), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (69 / 128), (35 / 64), (15 / 64), (31 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRRLRRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRRLRRLR)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRRLRRRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRRLRRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (69 / 128), (35 / 64), (31 / 128), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (69 / 128), (35 / 64), (31 / 128), (1 / 4)⟩ : Box) 0 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRRLRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (69 / 128), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (69 / 128), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (69 / 128), (35 / 64), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (69 / 128), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (69 / 128), (35 / 64), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (69 / 128), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRRLRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRRLRRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRRLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 3 = (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (17 / 32), (69 / 128), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 3 = (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (69 / 128), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRRLRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRRLRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 2 = (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (31 / 64), (63 / 128), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 2 = (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRRLR)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRRRTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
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
                  (Tree.witness (24 / 5) true))))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.witness (24 / 5) true))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 2 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 1 = (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 1 = (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 0 = (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 0 = (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLRR)

public theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLR_checked : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) := cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRLR
private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-61 / 96) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (29 / 192) false)))
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-48 / 37) false))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (15679283 / 100000000) false)))))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (25000000 / 5300587) true)))))
      (Tree.split
        (Tree.witness (7 / 48) false)
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.split
      (Tree.witness (32 / 7) true)
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.witness (29 / 192) false)
              (Tree.witness (32 / 7) true))))
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (1 / 2), (17 / 32), (5 / 8), (21 / 32), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (1 / 2), (17 / 32), (5 / 8), (21 / 32), (1 / 4), (5 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (15679283 / 100000000) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (29 / 192) false)
                    (Tree.split
                      (Tree.witness (32 / 7) true)
                      (Tree.witness (15679283 / 100000000) false)))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (32 / 7) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (32 / 7) true)
                      (Tree.witness (7 / 48) false)))
                  (Tree.witness (192 / 41) true))
                (Tree.witness (15679283 / 100000000) false)))))
        (Tree.witness (32 / 7) true))
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (7 / 48) false)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.witness (15679283 / 100000000) false))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRLR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (1 / 2), (17 / 32), (21 / 32), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (1 / 2), (17 / 32), (21 / 32), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (1 / 2), (17 / 32), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (1 / 2), (17 / 32), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) 3 = (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (1 / 2), (17 / 32), (5 / 8), (21 / 32), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (1 / 2), (17 / 32), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) 3 = (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (1 / 2), (17 / 32), (21 / 32), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (1 / 2), (17 / 32), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRLR)

public theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRL_checked : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (1 / 2), (17 / 32), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRL
private def cover5LLRRRRRRRLRLLLRLRLRLRRRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (192 / 43) true))
      (Tree.split
        (Tree.witness (-65 / 96) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.split
                (Tree.witness (-31 / 48) true)
                (Tree.split
                  (Tree.witness (-43 / 64) true)
                  (Tree.witness (192 / 43) true))))
            (Tree.witness (32 / 7) true))
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 11) true)
              (Tree.witness (-43 / 64) true))
            (Tree.witness (-65 / 96) true)))))
    (Tree.witness (-2 / 3) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRRRRRRRTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRR_checked : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLRLRRRRRRR
private def cover5LLRRRRRRRLRLLLRLRLRRRRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (-59 / 192) true)
    (Tree.split
      (Tree.witness (-1 / 3) true)
      (Tree.witness (48 / 11) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRRRRRRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (7 / 16), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (7 / 16), (1 / 2)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRRRRRRRTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLRLRRRRRRR_checked : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (7 / 16), (1 / 2)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLRRRRRRR
private def cover5LLRRRRRRRLRLLLRRRLLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-19 / 64) true)))
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-21 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-29 / 96) true)
                (Tree.split
                  (Tree.witness (-61 / 192) true)
                  (Tree.witness (32 / 7) true)))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.witness (-1 / 3) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-61 / 192) true)
                  (Tree.witness (-29 / 48) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-17 / 48) true))))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-21 / 64) true)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-21 / 64) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-71 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-5 / 16) true)
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-59 / 192) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-11 / 32) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-25 / 64) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-67 / 192) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLRRRLLLLLLL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (3 / 8)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRRRLLLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRRRLLLLLLRLTree : Tree :=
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
                      (Tree.witness (-9 / 32) true))
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (9 / 64) false)))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (13 / 96) false)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-121 / 192) true))
    (Tree.witness (-61 / 96) true))

private theorem cover5LLRRRRRRRLRLLLRRRLLLLLLRL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRRRLLLLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRRRLLLLLLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.split
                    (Tree.witness (-19 / 64) true)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.witness (-1638027 / 6250000) true)))))
        (Tree.split
          (Tree.witness (-19 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (9 / 64) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-61 / 192) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-5 / 16) true))))))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-9 / 32) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-7 / 24) true)
                    (Tree.witness (32 / 7) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true)))))
        (Tree.witness (13 / 96) false))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRRRLLLLLLRRLLL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRRRLLLLLLRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRRRLLLLLLRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-29 / 96) true)
            (Tree.split
              (Tree.witness (-29 / 96) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-31 / 96) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-31 / 96) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-5 / 16) true)))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-29 / 96) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.witness (-1 / 3) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-55 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-119 / 192) true)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-29 / 96) true))
              (Tree.split
                (Tree.witness (9 / 64) false)
                (Tree.witness (-19 / 64) true)))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-7 / 24) true)
                  (Tree.witness (-60607241 / 100000000) true))))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (13 / 96) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25 / 192) false))
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.witness (-5 / 16) true)))

private theorem cover5LLRRRRRRRLRLLLRRRLLLLLLRRLLR : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRRRLLLLLLRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRRRLLLLLLRRLL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-3 / 8), (-11 / 32), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-3 / 8), (-11 / 32), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 2 = (⟨(-1 / 8), (-3 / 32), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-3 / 8), (-11 / 32), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 2 = (⟨(-1 / 8), (-3 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-3 / 32), (-3 / 8), (-11 / 32), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRRRLLLLLLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRRRLLLLLLRRLLR)

private def cover5LLRRRRRRRLRLLLRRRLLLLLLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (32 / 7) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (13 / 96) false)
                  (Tree.witness (192 / 41) true))))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.witness (13 / 96) false)
            (Tree.witness (192 / 41) true)))
        (Tree.witness (32 / 7) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.split
            (Tree.witness (-61 / 192) true)
            (Tree.witness (25000000 / 5300587) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (32 / 7) true))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (192 / 43) true)
                    (Tree.witness (-60607241 / 100000000) true))))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-29 / 96) true)
            (Tree.witness (32 / 7) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-29 / 96) true)
              (Tree.split
                (Tree.witness (-29 / 96) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-31 / 96) true))))
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.witness (-60607241 / 100000000) true)))))))

private theorem cover5LLRRRRRRRLRLLLRRRLLLLLLRRLR : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-11 / 32), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-11 / 32), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRRRLLLLLLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRRRLLLLLLRRL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 1 = (⟨(-1 / 8), (-3 / 32), (-3 / 8), (-11 / 32), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 1 = (⟨(-1 / 8), (-3 / 32), (-11 / 32), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-3 / 32), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRRRLLLLLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRRRLLLLLLRRLR)

private def cover5LLRRRRRRRLRLLLRRRLLLLLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (9 / 64) false)
          (Tree.witness (-21 / 64) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-59 / 192) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (-31 / 96) true))
        (Tree.split
          (Tree.witness (25 / 192) false)
          (Tree.witness (-19 / 64) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.witness (-59 / 192) true)
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-19 / 64) true)
              (Tree.witness (192 / 41) true))
            (Tree.witness (23 / 192) false))))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-19 / 64) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-31 / 96) true)))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover5LLRRRRRRRLRLLLRRRLLLLLLRRR : Exterior false true false (⟨(-3 / 32), (-1 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 32), (-1 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRRRLLLLLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRRRLLLLLLRR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 0 = (⟨(-1 / 8), (-3 / 32), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 0 = (⟨(-3 / 32), (-1 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRRRLLLLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRRRLLLLLLRRR)


private theorem cover5LLRRRRRRRLRLLLRRRLLLLLLR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 4 = (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 4 = (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRRRLLLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRRRLLLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRRRLLLLLL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 3 = (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 3 = (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRRRLLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRRRLLLLLLR)

private def cover5LLRRRRRRRLRLLLRRRLLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-113 / 192) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-23 / 64) true)))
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
                (Tree.witness (-1 / 3) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.split
                          (Tree.witness (-60607241 / 100000000) true)
                          (Tree.witness (-29 / 96) true)))
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-29 / 96) true)))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-61 / 192) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true)))))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-29 / 96) true)
                        (Tree.split
                          (Tree.witness (-60607241 / 100000000) true)
                          (Tree.witness (-31 / 96) true)))
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-61 / 192) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLRRRLLLLLR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRRRLLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRRRLLLLL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 2 = (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 2 = (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRRRLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRRRLLLLLR)

private def cover5LLRRRRRRRLRLLLRRRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (192 / 43) true)
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (25000000 / 5300587) true)))))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRRRLLLLR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRRRLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRRRLLLL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 1 = (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 1 = (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRRRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRRRLLLLR)

private def cover5LLRRRRRRRLRLLLRRRLLLRTree : Tree :=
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
                    (Tree.witness (-71 / 192) true))
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-65 / 192) true)))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (23 / 192) false)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.split
                (Tree.witness (23 / 192) false)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (5 / 48) false))))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRRRLLLR : Exterior false true false (⟨(-1 / 16), (0), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 16), (0), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRRRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRRRLLL : Exterior false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 0 = (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 0 = (⟨(-1 / 16), (0), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRRRLLLR)

private def cover5LLRRRRRRRLRLLLRRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-21 / 64) true)
      (Tree.split
        (Tree.witness (-37 / 96) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-31 / 96) true)
            (Tree.split
              (Tree.witness (-67 / 192) true)
              (Tree.split
                (Tree.witness (-61 / 192) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-3 / 8) true))))))
          (Tree.witness (-25 / 64) true))))
    (Tree.split
      (Tree.witness (32 / 7) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-85 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-37 / 96) true))
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-17 / 48) true))))
              (Tree.witness (192 / 41) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (48 / 11) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-67 / 192) true)))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-35 / 96) true)))))

private theorem cover5LLRRRRRRRLRLLLRRRLLRL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRRRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRRRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-67 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-65 / 192) true)
              (Tree.split
                (Tree.witness (-5 / 16) true)
                (Tree.split
                  (Tree.witness (-65 / 192) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-61 / 192) true)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-23 / 64) true)))))
            (Tree.split
              (Tree.witness (-21 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (7 / 64) false)
                    (Tree.witness (-35 / 96) true))
                  (Tree.witness (7 / 64) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-73 / 192) true))
                  (Tree.witness (11 / 96) false)))))
          (Tree.witness (-3 / 8) true)))
      (Tree.split
        (Tree.witness (-13 / 32) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-11 / 32) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-19 / 32) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-35 / 96) true)))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-31 / 96) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-77 / 192) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (-77 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.split
                  (Tree.witness (48 / 11) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1 / 3) true))))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-11 / 32) true))
                  (Tree.witness (7 / 64) false))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-1 / 3) true)))
      (Tree.split
        (Tree.witness (-107 / 192) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (-11 / 32) true)))))

private theorem cover5LLRRRRRRRLRLLLRRRLLRR : Exterior false true false (⟨(-1 / 16), (0), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 16), (0), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRRRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRRRLLR : Exterior false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 16), (0), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRRRLLRR)


private theorem cover5LLRRRRRRRLRLLLRRRLL : Exterior false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRRRLLR)

public theorem cover5LLRRRRRRRLRLLLRRRLL_checked : Exterior false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (1 / 2)⟩ : Box) := cover5LLRRRRRRRLRLLLRRRLL

end CFM.Six.PhaseCover
