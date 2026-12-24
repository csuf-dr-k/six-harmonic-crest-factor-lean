module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover5LLLLLLLLTree : Tree :=
  (Tree.witness (16) true)

private theorem cover5LLLLLLLL : Exterior false true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 cover5LLLLLLLLTree (by decide +kernel)

private def cover5LLLLLLLRLTree : Tree :=
  (Tree.split
    (Tree.witness (96) true)
    (Tree.split
      (Tree.witness (192 / 71) false)
      (Tree.split
        (Tree.split
          (Tree.witness (32) true)
          (Tree.witness (-3 / 16) true))
        (Tree.witness (24) true))))

private theorem cover5LLLLLLLRL : Exterior false true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 cover5LLLLLLLRLTree (by decide +kernel)

private def cover5LLLLLLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (48) true)
      (Tree.split
        (Tree.witness (192 / 5) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-16 / 9) true)
              (Tree.split
                (Tree.witness (192 / 5) true)
                (Tree.witness (-191 / 192) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (64) true)
                  (Tree.split
                    (Tree.witness (5 / 16) false)
                    (Tree.witness (24) true)))
                (Tree.witness (-191 / 192) false))
              (Tree.split
                (Tree.witness (192 / 5) true)
                (Tree.witness (-63 / 64) false))))
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 35) true)
              (Tree.witness (192 / 11) true))
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 7) true)
                (Tree.witness (-192 / 107) true))
              (Tree.witness (96 / 5) true))))))
    (Tree.witness (64 / 3) true))

private theorem cover5LLLLLLLRRLL : Exterior false true false (⟨(-1), (-3 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1), (-3 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 1 cover5LLLLLLLRRLLTree (by decide +kernel)

private def cover5LLLLLLLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192 / 7) true)
      (Tree.split
        (Tree.witness (24) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (48) true)
                  (Tree.witness (55 / 192) false))
                (Tree.witness (-187 / 192) false))
              (Tree.split
                (Tree.witness (192 / 7) true)
                (Tree.split
                  (Tree.witness (192 / 7) true)
                  (Tree.witness (-191 / 192) false))))
            (Tree.split
              (Tree.split
                (Tree.witness (55 / 192) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-187 / 192) false)
                      (Tree.witness (53 / 192) false))
                    (Tree.split
                      (Tree.witness (-16 / 9) true)
                      (Tree.split
                        (Tree.witness (-192 / 109) true)
                        (Tree.witness (192 / 11) true))))
                  (Tree.witness (13 / 48) false)))
              (Tree.split
                (Tree.witness (96 / 5) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (24) true)
                      (Tree.witness (-89 / 192) true))
                    (Tree.witness (24) true))
                  (Tree.witness (9 / 32) false)))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (24) true)
                (Tree.witness (-24 / 13) true))
              (Tree.witness (192 / 11) true))
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 5) true)
                (Tree.split
                  (Tree.witness (192 / 11) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-24 / 13) true)
                      (Tree.witness (25 / 96) false))
                    (Tree.split
                      (Tree.witness (-32 / 17) true)
                      (Tree.split
                        (Tree.witness (-192 / 103) true)
                        (Tree.witness (96 / 7) true))))))
              (Tree.split
                (Tree.witness (192 / 7) true)
                (Tree.split
                  (Tree.witness (192 / 7) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (16) true)
                      (Tree.witness (13 / 48) false))
                    (Tree.witness (16) true)))))))))
    (Tree.split
      (Tree.witness (64) true)
      (Tree.split
        (Tree.witness (64) true)
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 5) true)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 5) true)
                (Tree.split
                  (Tree.witness (192 / 5) true)
                  (Tree.split
                    (Tree.witness (7 / 24) false)
                    (Tree.witness (96 / 5) true))))
              (Tree.witness (32) true)))
          (Tree.witness (64 / 3) true)))))

private theorem cover5LLLLLLLRRLR : Exterior false true false (⟨(-3 / 4), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 4), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 1 cover5LLLLLLLRRLRTree (by decide +kernel)


private theorem cover5LLLLLLLRRL : Exterior false true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(-1), (-3 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(-3 / 4), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 (hl.symm ▸ cover5LLLLLLLRRLL) (hr.symm ▸ cover5LLLLLLLRRLR)

private def cover5LLLLLLLRRRTree : Tree :=
  (Tree.witness (192 / 17) true)

private theorem cover5LLLLLLLRRR : Exterior false true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 cover5LLLLLLLRRRTree (by decide +kernel)


private theorem cover5LLLLLLLRR : Exterior false true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover5LLLLLLLRRL) (hr.symm ▸ cover5LLLLLLLRRR)


private theorem cover5LLLLLLLR : Exterior false true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover5LLLLLLLRL) (hr.symm ▸ cover5LLLLLLLRR)


private theorem cover5LLLLLLL : Exterior false true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover5LLLLLLLL) (hr.symm ▸ cover5LLLLLLLR)

private def cover5LLLLLLRTree : Tree :=
  (Tree.witness (96 / 5) true)

private theorem cover5LLLLLLR : Exterior false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 cover5LLLLLLRTree (by decide +kernel)


private theorem cover5LLLLLL : Exterior false true false (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover5LLLLLLL) (hr.symm ▸ cover5LLLLLLR)

private def cover5LLLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (64) true)
      (Tree.witness (192 / 67) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192) true)
              (Tree.split
                (Tree.witness (59 / 192) false)
                (Tree.witness (32) true)))
            (Tree.split
              (Tree.witness (192) true)
              (Tree.split
                (Tree.witness (55 / 192) false)
                (Tree.witness (192 / 7) true))))
          (Tree.witness (64) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (55 / 192) false)
                (Tree.witness (64 / 21) false))
              (Tree.witness (55 / 192) false))
            (Tree.witness (55 / 192) false))
          (Tree.split
            (Tree.split
              (Tree.witness (192) true)
              (Tree.split
                (Tree.witness (-53 / 96) true)
                (Tree.split
                  (Tree.witness (48) true)
                  (Tree.witness (55 / 192) false))))
            (Tree.split
              (Tree.witness (64) true)
              (Tree.witness (9 / 32) false)))))
      (Tree.split
        (Tree.witness (64 / 25) false)
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 71) false)
            (Tree.split
              (Tree.witness (64 / 23) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 79) false)
                  (Tree.witness (9 / 32) false))
                (Tree.witness (96 / 37) false))))
          (Tree.witness (96 / 37) false)))))

private theorem cover5LLLLLRLL : Exterior false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 cover5LLLLLRLLTree (by decide +kernel)

private def cover5LLLLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (64) true)
                (Tree.witness (23 / 96) false))
              (Tree.witness (24) true))))
        (Tree.witness (64) true))
      (Tree.witness (47 / 192) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 71) false)
          (Tree.witness (-47 / 192) true))
        (Tree.split
          (Tree.witness (32) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (16) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (5 / 24) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 7) true)
                (Tree.witness (5 / 24) false))
              (Tree.witness (8 / 3) false)))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (37 / 192) false)
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.witness (192 / 71) false)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (35 / 192) false)
              (Tree.witness (-1638027 / 6250000) true)))))))

private theorem cover5LLLLLRLRL : Exterior false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 cover5LLLLLRLRLTree (by decide +kernel)

private def cover5LLLLLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (48) true)
          (Tree.split
            (Tree.witness (17 / 64) false)
            (Tree.split
              (Tree.witness (24) true)
              (Tree.witness (1 / 4) false))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (48) true)
                  (Tree.split
                    (Tree.witness (24) true)
                    (Tree.split
                      (Tree.witness (-43 / 96) true)
                      (Tree.split
                        (Tree.witness (24) true)
                        (Tree.witness (1 / 4) false)))))
                (Tree.witness (24) true))
              (Tree.witness (47 / 192) false))
            (Tree.split
              (Tree.witness (64 / 3) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (23 / 96) false)
                  (Tree.split
                    (Tree.witness (15 / 64) false)
                    (Tree.witness (15 / 64) false)))
                (Tree.witness (96 / 5) true))))
          (Tree.split
            (Tree.witness (17 / 64) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (24) true)
                    (Tree.witness (47 / 192) false))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (49 / 192) false)
                            (Tree.witness (-192 / 109) true))
                          (Tree.witness (96 / 5) true))
                        (Tree.witness (47 / 192) false))
                      (Tree.witness (192 / 13) true))
                    (Tree.witness (49 / 192) false)))
                (Tree.split
                  (Tree.witness (96 / 5) true)
                  (Tree.split
                    (Tree.witness (96 / 5) true)
                    (Tree.split
                      (Tree.witness (47 / 192) false)
                      (Tree.witness (12) true)))))
              (Tree.witness (11 / 48) false)))))
      (Tree.split
        (Tree.witness (192 / 7) true)
        (Tree.split
          (Tree.witness (24) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (25 / 96) false)
                  (Tree.witness (-23 / 48) true))
                (Tree.witness (192 / 11) true))
              (Tree.witness (-47 / 96) true))
            (Tree.split
              (Tree.witness (16) true)
              (Tree.split
                (Tree.witness (11 / 48) false)
                (Tree.witness (192 / 11) true)))))))
    (Tree.witness (49 / 192) false))

private theorem cover5LLLLLRLRRL : Exterior false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 cover5LLLLLRLRRLTree (by decide +kernel)

private def cover5LLLLLRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (12) true)
      (Tree.split
        (Tree.witness (192 / 17) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 13) true)
                (Tree.split
                  (Tree.witness (192 / 13) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (12) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (47 / 192) false)
                          (Tree.witness (-48 / 25) true))
                        (Tree.witness (64 / 5) true)))
                    (Tree.witness (12) true))))
              (Tree.witness (96 / 7) true))
            (Tree.split
              (Tree.split
                (Tree.witness (12) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (96 / 7) true)
                      (Tree.witness (41 / 192) false))
                    (Tree.witness (12) true))
                  (Tree.split
                    (Tree.witness (43 / 192) false)
                    (Tree.split
                      (Tree.witness (32 / 3) true)
                      (Tree.witness (43 / 192) false)))))
              (Tree.split
                (Tree.witness (192 / 13) true)
                (Tree.split
                  (Tree.witness (192 / 13) true)
                  (Tree.split
                    (Tree.witness (7 / 32) false)
                    (Tree.witness (12) true))))))
          (Tree.witness (64 / 7) true))))
    (Tree.witness (12) true))

private theorem cover5LLLLLRLRRRL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 cover5LLLLLRLRRRLTree (by decide +kernel)

private def cover5LLLLLRLRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (96 / 5) true)
          (Tree.witness (11 / 48) false))
        (Tree.witness (96 / 37) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (17 / 64) false)
            (Tree.witness (96 / 7) true))
          (Tree.witness (43 / 192) false))
        (Tree.split
          (Tree.witness (192 / 19) true)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 77) false)
              (Tree.split
                (Tree.witness (192 / 77) false)
                (Tree.split
                  (Tree.witness (7 / 32) false)
                  (Tree.witness (12 / 5) false))))
            (Tree.witness (12 / 5) false)))))
    (Tree.split
      (Tree.split
        (Tree.witness (11 / 48) false)
        (Tree.split
          (Tree.witness (-7 / 32) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (19 / 96) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (32 / 13) false)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (1 / 6) false)
                  (Tree.witness (-1638027 / 6250000) true)))))))
      (Tree.split
        (Tree.witness (7 / 32) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 7) true)
              (Tree.split
                (Tree.witness (-41 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-37 / 192) true)
                      (Tree.witness (48 / 5) true))
                    (Tree.witness (13 / 64) false))
                  (Tree.witness (-15 / 64) true))))
            (Tree.witness (96 / 11) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (13 / 64) false)
                  (Tree.witness (96 / 41) false))
                (Tree.split
                  (Tree.witness (19 / 96) false)
                  (Tree.split
                    (Tree.witness (-11 / 64) true)
                    (Tree.witness (5 / 24) false))))
              (Tree.split
                (Tree.split
                  (Tree.witness (35 / 192) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (35 / 192) false)
                  (Tree.split
                    (Tree.witness (-7 / 32) true)
                    (Tree.witness (35 / 192) false)))))
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 11) true)
                (Tree.split
                  (Tree.witness (37 / 192) false)
                  (Tree.witness (16 / 7) false)))
              (Tree.split
                (Tree.split
                  (Tree.witness (17 / 96) false)
                  (Tree.witness (-1 / 4) true))
                (Tree.witness (13 / 64) false))))))))

private theorem cover5LLLLLRLRRRRL : Exterior false true false (⟨(-1 / 4), (0), (-1), (-3 / 4), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (0), (-1), (-3 / 4), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 cover5LLLLLRLRRRRLTree (by decide +kernel)

private def cover5LLLLLRLRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (96 / 7) true)
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 11) true)
          (Tree.witness (15 / 64) false))
        (Tree.witness (32 / 3) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (16) true)
          (Tree.witness (35 / 192) false))
        (Tree.split
          (Tree.witness (12) true)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 17) true)
              (Tree.witness (1 / 6) false))
            (Tree.witness (192 / 17) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (5 / 24) false)
            (Tree.witness (96 / 7) true))
          (Tree.witness (3 / 16) false))
        (Tree.split
          (Tree.witness (192 / 19) true)
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 5) true)
              (Tree.split
                (Tree.witness (3 / 16) false)
                (Tree.witness (3 / 16) false)))
            (Tree.witness (48 / 5) true))))))

private theorem cover5LLLLLRLRRRRR : Exterior false true false (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 cover5LLLLLRLRRRRRTree (by decide +kernel)


private theorem cover5LLLLLRLRRRR : Exterior false true false (⟨(-1 / 4), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 = (⟨(-1 / 4), (0), (-1), (-3 / 4), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 = (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 (hl.symm ▸ cover5LLLLLRLRRRRL) (hr.symm ▸ cover5LLLLLRLRRRRR)


private theorem cover5LLLLLRLRRR : Exterior false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 = (⟨(-1 / 2), (-1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 = (⟨(-1 / 4), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 (hl.symm ▸ cover5LLLLLRLRRRL) (hr.symm ▸ cover5LLLLLRLRRRR)


private theorem cover5LLLLLRLRR : Exterior false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover5LLLLLRLRRL) (hr.symm ▸ cover5LLLLLRLRRR)


private theorem cover5LLLLLRLR : Exterior false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover5LLLLLRLRL) (hr.symm ▸ cover5LLLLLRLRR)


private theorem cover5LLLLLRL : Exterior false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover5LLLLLRLL) (hr.symm ▸ cover5LLLLLRLR)

private def cover5LLLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (48) true)
      (Tree.split
        (Tree.witness (48) true)
        (Tree.witness (192 / 13) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 5) true)
        (Tree.split
          (Tree.witness (192 / 7) true)
          (Tree.split
            (Tree.split
              (Tree.witness (24) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (96 / 7) true)))
            (Tree.witness (64 / 3) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 3) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (64) true)
                (Tree.split
                  (Tree.witness (-109 / 192) true)
                  (Tree.witness (24) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-25 / 48) true)
                  (Tree.witness (24) true))
                (Tree.witness (-101 / 192) true)))
            (Tree.witness (16) true)))
        (Tree.witness (192 / 17) true))))

private theorem cover5LLLLLRR : Exterior false true false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 cover5LLLLLRRTree (by decide +kernel)


private theorem cover5LLLLLR : Exterior false true false (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover5LLLLLRL) (hr.symm ▸ cover5LLLLLRR)


private theorem cover5LLLLL : Exterior false true false (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover5LLLLLL) (hr.symm ▸ cover5LLLLLR)

private def cover5LLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (64 / 29) false)
        (Tree.split
          (Tree.witness (-11 / 48) true)
          (Tree.witness (192 / 91) false)))
      (Tree.witness (64 / 31) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 41) false)
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.witness (192 / 89) false))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-35 / 192) true)
                (Tree.witness (192 / 85) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (16 / 7) false)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-47 / 192) true)
                        (Tree.split
                          (Tree.witness (-11 / 48) true)
                          (Tree.split
                            (Tree.witness (192 / 83) false)
                            (Tree.witness (-1638027 / 6250000) true))))
                      (Tree.witness (-1638027 / 6250000) true))))
                (Tree.witness (24 / 11) false)))
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 27) false)
            (Tree.split
              (Tree.witness (24 / 11) false)
              (Tree.split
                (Tree.witness (-31 / 96) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (16 / 7) false)
                      (Tree.witness (-65 / 192) true))
                    (Tree.witness (192 / 85) false))
                  (Tree.witness (96 / 47) false)))))
          (Tree.witness (192 / 85) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (12 / 5) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (192 / 19) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 41) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (64 / 29) false)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (96 / 7) true)
                      (Tree.witness (-1638027 / 6250000) true))))))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.witness (96 / 47) false)))))

private theorem cover5LLLLR : Exterior false true false (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 cover5LLLLRTree (by decide +kernel)


private theorem cover5LLLL : Exterior false true false (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover5LLLLL) (hr.symm ▸ cover5LLLLR)

public theorem cover5LLLL_checked : Exterior false true false (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) := cover5LLLL
private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRRTree : Tree :=
  (Tree.witness (-60607241 / 100000000) true)

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) 3 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRRTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRR_checked : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) := cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRR
private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRRTree : Tree :=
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
                      (Tree.witness (-50000000 / 18699419) true)
                      (Tree.witness (-113 / 192) true)))
                  (Tree.witness (-192 / 73) true))
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.witness (-115 / 192) true))
            (Tree.witness (-60607241 / 100000000) true)))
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
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (-50000000 / 18699419) true))
                        (Tree.witness (-60607241 / 100000000) true))
                      (Tree.witness (15679283 / 100000000) false)))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (15679283 / 100000000) false))))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) 1 cover5LLRRRRRRRLRLLLLLLLLRRRLLRRTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRR_checked : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) := cover5LLRRRRRRRLRLLLLLLLLRRRLLRR
private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLRTree : Tree :=
  (Tree.split
    (Tree.witness (15679283 / 100000000) false)
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-50000000 / 18699419) true)))
      (Tree.witness (15679283 / 100000000) false)))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (37 / 64), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (37 / 64), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) 4 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLRTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLR_checked : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (37 / 64), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) := cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLR
private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLLTree : Tree :=
  (Tree.witness (-50000000 / 38852541) false)

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (15 / 64), (31 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (15 / 64), (31 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-50000000 / 38852541) false)))))
        (Tree.witness (-50000000 / 38852541) false))
      (Tree.witness (-50000000 / 18699419) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.witness (-50000000 / 38852541) false))
      (Tree.witness (-50000000 / 38852541) false)))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRL : Exterior false true false (⟨(-3 / 16), (-47 / 256), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-47 / 256), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 1 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLLLTree : Tree :=
  (Tree.witness (-60607241 / 100000000) true)

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLLL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (31 / 128), (63 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (31 / 128), (63 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-8 / 3) true)
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-50000000 / 18699419) true)))))))
      (Tree.witness (-50000000 / 18699419) true))
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (-50000000 / 38852541) false)))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLLRL : Exterior false true false (⟨(-47 / 256), (-93 / 512), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-93 / 512), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) 1 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-50000000 / 18699419) true))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-8 / 3) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (25000000 / 5300587) true))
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
                      (Tree.witness (25000000 / 5300587) true)))))
              (Tree.witness (-50000000 / 18699419) true))
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.witness (-50000000 / 18699419) true))
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (25000000 / 5300587) true)
                          (Tree.witness (-50000000 / 18699419) true))
                        (Tree.witness (-50000000 / 18699419) true))
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.witness (-60607241 / 100000000) true)))
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-60607241 / 100000000) true)
                            (Tree.witness (25000000 / 5300587) true))
                          (Tree.split
                            (Tree.witness (-60607241 / 100000000) true)
                            (Tree.split
                              (Tree.split
                                (Tree.witness (-50000000 / 18699419) true)
                                (Tree.witness (25000000 / 5300587) true))
                              (Tree.witness (-60607241 / 100000000) true))))
                        (Tree.witness (-50000000 / 18699419) true))
                      (Tree.witness (-60607241 / 100000000) true)))))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLLRRL : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) 2 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLLRRR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-199 / 512), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-23 / 128), (-199 / 512), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) 2 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLLRR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) 1 = (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) 1 = (⟨(-93 / 512), (-23 / 128), (-199 / 512), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLLRRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLLR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) 0 = (⟨(-47 / 256), (-93 / 512), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) 0 = (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLLRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (31 / 128), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (31 / 128), (1 / 4)⟩ : Box) 4 = (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (31 / 128), (63 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (31 / 128), (1 / 4)⟩ : Box) 4 = (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (31 / 128), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-50000000 / 38852541) false)
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLRL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (31 / 128), (63 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (31 / 128), (63 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-50000000 / 18699419) true)))
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (-50000000 / 18699419) true)))))
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    Tree.localLeaf)
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    Tree.localLeaf))
                (Tree.witness (-50000000 / 18699419) true))))))
      (Tree.witness (-50000000 / 18699419) true))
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
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    Tree.localLeaf))
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.witness (25000000 / 5300587) true)))))
      (Tree.witness (-50000000 / 38852541) false)))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLRRL : Exterior false true false (⟨(-47 / 256), (-93 / 512), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-93 / 512), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) 1 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLRRRLLLLTree : Tree :=
  (Tree.witness (-60607241 / 100000000) true)

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLRRRLLLL : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (63 / 256), (127 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (63 / 256), (127 / 512)⟩ : Box) 0 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLRRRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLRRRLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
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
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-50000000 / 18699419) true)))))
        (Tree.split
          (Tree.witness (-8 / 3) true)
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) true)
                      (Tree.split
                        (Tree.witness (-50000000 / 18699419) true)
                        (Tree.witness (25000000 / 5300587) true)))
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.split
                        (Tree.witness (-50000000 / 18699419) true)
                        (Tree.witness (25000000 / 5300587) true)))))
                (Tree.witness (-50000000 / 18699419) true))))))
      (Tree.witness (-50000000 / 18699419) true))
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
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (25000000 / 5300587) true))))
              (Tree.witness (25000000 / 5300587) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-50000000 / 18699419) true)))
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLRRRLLLRL : Exterior false true false (⟨(-93 / 512), (-185 / 1024), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-185 / 1024), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) 1 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLRRRLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLRRRLLLRRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-60607241 / 100000000) true)
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.witness (-60607241 / 100000000) true))))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-8 / 3) true))
                    (Tree.witness (-50000000 / 18699419) true)))
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (-29 / 48) true)))))
          (Tree.witness (-50000000 / 18699419) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLRRRLLLRRLLL : Exterior false true false (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (145 / 256), (581 / 1024), (127 / 512), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (145 / 256), (581 / 1024), (127 / 512), (1 / 4)⟩ : Box) 4 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLRRRLLLRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLRRRLLLRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (-60607241 / 100000000) true))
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
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (-50000000 / 18699419) true)))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (-50000000 / 18699419) true))
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (25000000 / 5300587) true))))))))
          (Tree.witness (-50000000 / 18699419) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-50000000 / 18699419) true)))))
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
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (25000000 / 5300587) true)))
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.witness (15679283 / 100000000) false))))
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLRRRLLLRRLLR : Exterior false true false (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (581 / 1024), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (581 / 1024), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) 4 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLRRRLLLRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLRRRLLLRRLL : Exterior false true false (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) 3 = (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (145 / 256), (581 / 1024), (127 / 512), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) 3 = (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (581 / 1024), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLRRRLLLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLRRRLLLRRLLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLRRRLLLRRLRTree : Tree :=
  (Tree.witness (-50000000 / 18699419) true)

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLRRRLLLRRLR : Exterior false true false (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-399 / 1024), (521 / 1024), (261 / 512), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-399 / 1024), (521 / 1024), (261 / 512), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) 3 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLRRRLLLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLRRRLLLRRL : Exterior false true false (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-399 / 1024), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-399 / 1024), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) 2 = (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-399 / 1024), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) 2 = (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-399 / 1024), (521 / 1024), (261 / 512), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-399 / 1024), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLRRRLLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLRRRLLLRRLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLRRRLLLRRRTree : Tree :=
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
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLRRRLLLRRR : Exterior false true false (⟨(-185 / 1024), (-23 / 128), (-399 / 1024), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-185 / 1024), (-23 / 128), (-399 / 1024), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) 2 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLRRRLLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLRRRLLLRR : Exterior false true false (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) 1 = (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-399 / 1024), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) 1 = (⟨(-185 / 1024), (-23 / 128), (-399 / 1024), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLRRRLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLRRRLLLRRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLRRRLLLR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) 0 = (⟨(-93 / 512), (-185 / 1024), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) 0 = (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLRRRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLRRRLLLRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLRRRLLL : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (63 / 256), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (63 / 256), (1 / 4)⟩ : Box) 4 = (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (63 / 256), (127 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (63 / 256), (1 / 4)⟩ : Box) 4 = (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (63 / 256), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLRRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLRRRLLLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.witness (15679283 / 100000000) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-50000000 / 38852541) false)
                        Tree.localLeaf)
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        Tree.localLeaf))
                    (Tree.witness (-50000000 / 18699419) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        Tree.localLeaf))
                    (Tree.witness (-50000000 / 38852541) false)))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true)))
              Tree.localLeaf)
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (15679283 / 100000000) false))
              Tree.localLeaf))
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              Tree.localLeaf)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              Tree.localLeaf))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              Tree.localLeaf)
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-50000000 / 18699419) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              Tree.localLeaf)
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              Tree.localLeaf))))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLRRRLLR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (291 / 512), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (291 / 512), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) 4 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLRRRLL : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) 3 = (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) 3 = (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (291 / 512), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLRRRLLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.split
      (Tree.witness (-50000000 / 18699419) true)
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLRRRLR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (261 / 512), (131 / 256), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (261 / 512), (131 / 256), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) 3 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLRRRL : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) 2 = (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) 2 = (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (261 / 512), (131 / 256), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLRRRLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLRRRRTree : Tree :=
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
                  Tree.localLeaf)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  Tree.localLeaf))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  Tree.localLeaf)))
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  Tree.localLeaf))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLRRRR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-199 / 512), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-23 / 128), (-199 / 512), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) 2 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLRRR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) 1 = (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) 1 = (⟨(-93 / 512), (-23 / 128), (-199 / 512), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLRRRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLRR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) 0 = (⟨(-47 / 256), (-93 / 512), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) 0 = (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLRRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 4 = (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (31 / 128), (63 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 4 = (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 3 = (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 3 = (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLRTree : Tree :=
  (Tree.witness (-50000000 / 38852541) false)

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 3 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 2 = (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 2 = (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRRTree : Tree :=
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
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.witness (-50000000 / 38852541) false))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 2 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 1 = (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 1 = (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 0 = (⟨(-3 / 16), (-47 / 256), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 0 = (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (15 / 64), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (15 / 64), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (15 / 64), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (15 / 64), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRRLTree : Tree :=
  (Tree.witness (-50000000 / 38852541) false)

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRRL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (15 / 64), (31 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (15 / 64), (31 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRRRLTree : Tree :=
  (Tree.witness (-50000000 / 38852541) false)

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRRRL : Exterior false true false (⟨(-3 / 16), (-47 / 256), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (31 / 128), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-47 / 256), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (31 / 128), (1 / 4)⟩ : Box) 1 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) true)
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-50000000 / 38852541) false)
                            Tree.localLeaf)
                          (Tree.witness (-50000000 / 38852541) false))
                        (Tree.witness (-50000000 / 18699419) true)))))
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.witness (-50000000 / 18699419) true))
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
                            Tree.localLeaf)
                          (Tree.witness (-50000000 / 38852541) false))
                        (Tree.witness (-50000000 / 38852541) false))
                      (Tree.split
                        (Tree.split
                          (Tree.witness (25000000 / 5300587) true)
                          (Tree.witness (-50000000 / 38852541) false))
                        (Tree.witness (-50000000 / 38852541) false)))))
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.witness (-50000000 / 38852541) false)))
          (Tree.split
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
                            Tree.localLeaf)
                          (Tree.witness (15679283 / 100000000) false))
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
                            Tree.localLeaf)
                          (Tree.witness (15679283 / 100000000) false))
                        (Tree.witness (-50000000 / 38852541) false))
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (15679283 / 100000000) false)
                            Tree.localLeaf)
                          (Tree.witness (15679283 / 100000000) false))
                        (Tree.witness (-50000000 / 38852541) false)))
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-60607241 / 100000000) true))))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-50000000 / 38852541) false)))))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (15679283 / 100000000) false))))
    (Tree.witness (-50000000 / 38852541) false))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRRRRL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (31 / 128), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (31 / 128), (1 / 4)⟩ : Box) 2 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-50000000 / 38852541) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.witness (-60607241 / 100000000) true))
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (15679283 / 100000000) false))))
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-50000000 / 38852541) false))))))
    (Tree.witness (-50000000 / 38852541) false))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRRRRR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (31 / 128), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (31 / 128), (1 / 4)⟩ : Box) 2 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRRRR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (31 / 128), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (31 / 128), (1 / 4)⟩ : Box) 1 = (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (31 / 128), (1 / 4)⟩ : Box) 1 = (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (31 / 128), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRRRRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRRR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (31 / 128), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (31 / 128), (1 / 4)⟩ : Box) 0 = (⟨(-3 / 16), (-47 / 256), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (31 / 128), (1 / 4)⟩ : Box) 0 = (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (31 / 128), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRRRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) 3 = (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) 3 = (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLRR)

public theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLR_checked : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) := cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLR
private def cover5LLRRRRRRRLRLLLRLRLRLRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-192 / 145) false)
      (Tree.witness (-65 / 96) true))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (1 / 4), (5 / 16)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRRRRLTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRL_checked : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (1 / 4), (5 / 16)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLRLRRRRL
private def cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-41 / 64) true)
          (Tree.split
            (Tree.witness (-2 / 3) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (9 / 64) false)
                  (Tree.witness (-125 / 192) true))
                (Tree.witness (-21 / 32) true))
              (Tree.witness (-21 / 32) true))))
        (Tree.witness (-127 / 192) true))
      (Tree.witness (-2 / 3) true))
    (Tree.witness (-2 / 3) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLLL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLLRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (48 / 11) true)
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 43) true)
          (Tree.split
            (Tree.witness (-61 / 96) true)
            (Tree.split
              (Tree.witness (-21 / 32) true)
              (Tree.witness (48 / 11) true))))
        (Tree.witness (192 / 43) true)))
    (Tree.witness (192 / 43) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLLRLLLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (11 / 32), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (11 / 32), (3 / 8)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLLRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLLRLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 43) true)
        (Tree.split
          (Tree.split
            (Tree.witness (48 / 11) true)
            (Tree.witness (13 / 96) false))
          (Tree.witness (192 / 43) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 43) true)
                (Tree.witness (-41 / 64) true))
              (Tree.witness (-41 / 64) true))
            (Tree.witness (-41 / 64) true))
          (Tree.witness (48 / 11) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-41 / 64) true)
                    (Tree.witness (192 / 43) true))
                  (Tree.witness (9 / 64) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-125 / 192) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (48 / 11) true)
                          (Tree.witness (-31 / 48) true))
                        (Tree.witness (-31 / 48) true))
                      (Tree.witness (-31 / 48) true)))
                  (Tree.split
                    (Tree.witness (-125 / 192) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (9 / 64) false)
                        (Tree.witness (-41 / 64) true))
                      (Tree.witness (-41 / 64) true)))))
              (Tree.split
                (Tree.witness (192 / 43) true)
                (Tree.witness (-31 / 48) true)))
            (Tree.witness (9 / 64) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-53 / 192) true)
                (Tree.split
                  (Tree.witness (48 / 11) true)
                  (Tree.witness (-13 / 48) true)))
              (Tree.witness (192 / 43) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-53 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-53 / 192) true)
                        (Tree.witness (-31 / 48) true))
                      (Tree.witness (-31 / 48) true))
                    (Tree.witness (-9 / 32) true))
                  (Tree.split
                    (Tree.witness (9 / 64) false)
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.witness (48 / 11) true))))))
    (Tree.witness (192 / 43) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLLRLLLRLL : Exterior false true false (⟨(-5 / 32), (-19 / 128), (-5 / 16), (-19 / 64), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (11 / 32), (23 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-19 / 128), (-5 / 16), (-19 / 64), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (11 / 32), (23 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLLRLLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLLRLLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (13 / 96) false)
          (Tree.witness (192 / 43) true))
        (Tree.witness (13 / 96) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-125 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 11) true)
                (Tree.split
                  (Tree.witness (-41 / 64) true)
                  (Tree.split
                    (Tree.witness (-125 / 192) true)
                    (Tree.witness (-53 / 192) true))))
              (Tree.witness (192 / 43) true))
            (Tree.witness (-41 / 64) true)))
        (Tree.split
          (Tree.witness (-125 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (13 / 96) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-125 / 192) true)
                    (Tree.witness (-9 / 32) true))
                  (Tree.witness (13 / 96) false)))
              (Tree.split
                (Tree.witness (9 / 64) false)
                (Tree.witness (-31 / 48) true)))
            (Tree.witness (13 / 96) false)))))
    (Tree.split
      (Tree.witness (192 / 43) true)
      (Tree.witness (-31 / 48) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLLRLLLRLR : Exterior false true false (⟨(-19 / 128), (-9 / 64), (-5 / 16), (-19 / 64), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (11 / 32), (23 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-19 / 128), (-9 / 64), (-5 / 16), (-19 / 64), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (11 / 32), (23 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLLRLLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLLRLLLRL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (11 / 32), (23 / 64)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (11 / 32), (23 / 64)⟩ : Box) 0 = (⟨(-5 / 32), (-19 / 128), (-5 / 16), (-19 / 64), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (11 / 32), (23 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (11 / 32), (23 / 64)⟩ : Box) 0 = (⟨(-19 / 128), (-9 / 64), (-5 / 16), (-19 / 64), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (11 / 32), (23 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (11 / 32), (23 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLLRLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLLRLLLRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLLRLLLRRTree : Tree :=
  (Tree.split
    (Tree.witness (48 / 11) true)
    (Tree.split
      (Tree.split
        (Tree.witness (-55 / 192) true)
        (Tree.split
          (Tree.witness (48 / 11) true)
          (Tree.witness (-53 / 192) true)))
      (Tree.witness (192 / 43) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLLRLLLRR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (23 / 64), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (23 / 64), (3 / 8)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLLRLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLLRLLLR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 4 = (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (11 / 32), (23 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 4 = (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (23 / 64), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLLRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLLRLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLLRLLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (9 / 16), (37 / 64), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (9 / 16), (37 / 64), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 3 = (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (9 / 16), (37 / 64), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 3 = (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (9 / 16), (37 / 64), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLLRLLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLLRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-125 / 192) true)
              (Tree.witness (192 / 43) true))
            (Tree.split
              (Tree.witness (-125 / 192) true)
              (Tree.split
                (Tree.witness (48 / 11) true)
                (Tree.witness (-41 / 64) true))))
          (Tree.witness (-31 / 48) true))
        (Tree.witness (-125 / 192) true))
      (Tree.witness (-125 / 192) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 43) true)
          (Tree.split
            (Tree.witness (48 / 11) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-9 / 32) true)
                    (Tree.split
                      (Tree.witness (-121 / 192) true)
                      (Tree.split
                        (Tree.witness (-31 / 48) true)
                        (Tree.witness (-55 / 192) true))))
                  (Tree.witness (192 / 43) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-61 / 96) true)
                      (Tree.split
                        (Tree.witness (-31 / 48) true)
                        (Tree.witness (-55 / 192) true)))
                    (Tree.witness (-31 / 48) true))
                  (Tree.witness (-31 / 48) true)))
              (Tree.witness (-55 / 192) true))))
        (Tree.witness (192 / 43) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 43) true)
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 11) true)
                (Tree.witness (-41 / 64) true))
              (Tree.witness (-7 / 24) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-125 / 192) true)
              (Tree.witness (48 / 11) true))
            (Tree.split
              (Tree.witness (-31 / 48) true)
              (Tree.split
                (Tree.witness (-55 / 192) true)
                (Tree.split
                  (Tree.witness (-7 / 24) true)
                  (Tree.witness (-31 / 48) true))))))
        (Tree.witness (48 / 11) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLLRLLRL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (11 / 16), (45 / 64), (11 / 32), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (11 / 16), (45 / 64), (11 / 32), (3 / 8)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLLRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLLRLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-125 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (48 / 11) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (48 / 11) true)
                        (Tree.witness (-31 / 48) true))
                      (Tree.witness (-9 / 32) true)))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-125 / 192) true)
                      (Tree.witness (48 / 11) true))
                    (Tree.split
                      (Tree.witness (-31 / 48) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-9 / 32) true)
                          (Tree.witness (-41 / 64) true))
                        (Tree.witness (-41 / 64) true)))))
                (Tree.witness (48 / 11) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-61 / 96) true)
                    (Tree.split
                      (Tree.witness (-125 / 192) true)
                      (Tree.witness (-53 / 192) true)))
                  (Tree.witness (-31 / 48) true))
                (Tree.witness (-31 / 48) true))))
          (Tree.split
            (Tree.witness (-31 / 48) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-13 / 48) true)
                          (Tree.witness (-41 / 64) true))
                        (Tree.witness (-41 / 64) true))
                      (Tree.witness (-9 / 32) true))
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-53 / 192) true)
                          (Tree.split
                            (Tree.witness (48 / 11) true)
                            (Tree.witness (-31 / 48) true)))
                        (Tree.split
                          (Tree.witness (-13 / 48) true)
                          (Tree.witness (-31 / 48) true)))
                      (Tree.witness (-9 / 32) true)))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-31 / 48) true)
                      (Tree.split
                        (Tree.witness (-53 / 192) true)
                        (Tree.split
                          (Tree.witness (-9 / 32) true)
                          (Tree.witness (-31 / 48) true))))
                    (Tree.split
                      (Tree.witness (-31 / 48) true)
                      (Tree.witness (-53 / 192) true))))
                (Tree.split
                  (Tree.witness (48 / 11) true)
                  (Tree.witness (-41 / 64) true)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-125 / 192) true)
                      (Tree.witness (-53 / 192) true))
                    (Tree.split
                      (Tree.witness (-31 / 48) true)
                      (Tree.witness (-53 / 192) true)))
                  (Tree.witness (-31 / 48) true))
                (Tree.witness (-31 / 48) true)))))
        (Tree.witness (-41 / 64) true))
      (Tree.witness (-41 / 64) true))
    (Tree.witness (-31 / 48) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLLRLLRRL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (45 / 64), (23 / 32), (11 / 32), (23 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (45 / 64), (23 / 32), (11 / 32), (23 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLLRLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLLRLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (48 / 11) true)
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.witness (192 / 43) true)))
          (Tree.witness (-7 / 24) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-55 / 192) true)
              (Tree.witness (48 / 11) true))
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.split
                (Tree.witness (-53 / 192) true)
                (Tree.split
                  (Tree.witness (48 / 11) true)
                  (Tree.split
                    (Tree.witness (-41 / 64) true)
                    (Tree.witness (-55 / 192) true))))))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-9 / 32) true)
                (Tree.witness (-4 / 3) false))
              (Tree.split
                (Tree.witness (48 / 11) true)
                (Tree.witness (-41 / 64) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-31 / 48) true)
                    (Tree.witness (-55 / 192) true))
                  (Tree.witness (-53 / 192) true))
                (Tree.witness (-41 / 64) true))
              (Tree.witness (-41 / 64) true)))
          (Tree.witness (-55 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-9 / 32) true)
                (Tree.witness (-4 / 3) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (48 / 11) true)
                  (Tree.split
                    (Tree.witness (-4 / 3) false)
                    (Tree.witness (-9 / 32) true)))
                (Tree.witness (-4 / 3) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (-9 / 32) true)
                (Tree.split
                  (Tree.witness (-41 / 64) true)
                  (Tree.split
                    (Tree.witness (-125 / 192) true)
                    (Tree.witness (-55 / 192) true))))
              (Tree.split
                (Tree.split
                  (Tree.witness (-41 / 64) true)
                  (Tree.split
                    (Tree.witness (-125 / 192) true)
                    (Tree.witness (-9 / 32) true)))
                (Tree.witness (-125 / 192) true))))
          (Tree.witness (-55 / 192) true))))
    (Tree.split
      (Tree.witness (192 / 43) true)
      (Tree.split
        (Tree.witness (48 / 11) true)
        (Tree.split
          (Tree.split
            (Tree.witness (48 / 11) true)
            (Tree.witness (-125 / 192) true))
          (Tree.witness (48 / 11) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLLRLLRRRL : Exterior false true false (⟨(-5 / 32), (-19 / 128), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (45 / 64), (23 / 32), (23 / 64), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-19 / 128), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (45 / 64), (23 / 32), (23 / 64), (3 / 8)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLLRLLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLLRLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.witness (48 / 11) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-9 / 32) true)
                (Tree.witness (-31 / 48) true))
              (Tree.witness (-31 / 48) true)))
          (Tree.witness (-7 / 24) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.split
                (Tree.witness (48 / 11) true)
                (Tree.split
                  (Tree.witness (-41 / 64) true)
                  (Tree.split
                    (Tree.witness (-125 / 192) true)
                    (Tree.witness (-9 / 32) true)))))
            (Tree.split
              (Tree.witness (-53 / 192) true)
              (Tree.witness (-41 / 64) true)))
          (Tree.witness (-55 / 192) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-31 / 48) true)
          (Tree.witness (-9 / 32) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-41 / 64) true)
                  (Tree.witness (-53 / 192) true))
                (Tree.witness (-125 / 192) true))
              (Tree.witness (-125 / 192) true))
            (Tree.witness (-125 / 192) true))
          (Tree.witness (-9 / 32) true))))
    (Tree.split
      (Tree.witness (48 / 11) true)
      (Tree.split
        (Tree.witness (-61 / 96) true)
        (Tree.split
          (Tree.witness (-21 / 32) true)
          (Tree.split
            (Tree.witness (48 / 11) true)
            (Tree.witness (-31 / 48) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLLRLLRRRR : Exterior false true false (⟨(-19 / 128), (-9 / 64), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (45 / 64), (23 / 32), (23 / 64), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-19 / 128), (-9 / 64), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (45 / 64), (23 / 32), (23 / 64), (3 / 8)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLLRLLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLLRLLRRR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (45 / 64), (23 / 32), (23 / 64), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (45 / 64), (23 / 32), (23 / 64), (3 / 8)⟩ : Box) 0 = (⟨(-5 / 32), (-19 / 128), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (45 / 64), (23 / 32), (23 / 64), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (45 / 64), (23 / 32), (23 / 64), (3 / 8)⟩ : Box) 0 = (⟨(-19 / 128), (-9 / 64), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (45 / 64), (23 / 32), (23 / 64), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (45 / 64), (23 / 32), (23 / 64), (3 / 8)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLLRLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLLRLLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLLRLLRR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (45 / 64), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (45 / 64), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 4 = (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (45 / 64), (23 / 32), (11 / 32), (23 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (45 / 64), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 4 = (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (45 / 64), (23 / 32), (23 / 64), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (45 / 64), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLLRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLLRLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLLRLLR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 3 = (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (11 / 16), (45 / 64), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 3 = (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (45 / 64), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLLRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLLRLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 2 = (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (9 / 16), (37 / 64), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 2 = (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLLRLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (192 / 43) true)
    (Tree.split
      (Tree.witness (192 / 43) true)
      (Tree.split
        (Tree.witness (-21 / 32) true)
        (Tree.witness (192 / 43) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLLRLR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLLRL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 1 = (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 1 = (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLLRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-41 / 64) true)
              (Tree.witness (9 / 64) false))
            (Tree.witness (-21 / 32) true))
          (Tree.witness (-21 / 32) true))
        (Tree.witness (-21 / 32) true))
      (Tree.split
        (Tree.witness (48 / 11) true)
        (Tree.split
          (Tree.split
            (Tree.witness (48 / 11) true)
            (Tree.split
              (Tree.witness (48 / 11) true)
              (Tree.split
                (Tree.witness (-125 / 192) true)
                (Tree.witness (-55 / 192) true))))
          (Tree.witness (192 / 43) true))))
    (Tree.split
      (Tree.witness (9 / 64) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-9 / 32) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-55 / 192) true)
                    (Tree.witness (192 / 43) true))
                  (Tree.witness (13 / 96) false))
                (Tree.witness (-7 / 24) true))
              (Tree.split
                (Tree.witness (13 / 96) false)
                (Tree.witness (-7 / 24) true))))
          (Tree.witness (48 / 11) true))
        (Tree.split
          (Tree.split
            (Tree.witness (25 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-125 / 192) true)
                (Tree.witness (-55 / 192) true))
              (Tree.witness (25 / 192) false)))
          (Tree.split
            (Tree.witness (13 / 96) false)
            (Tree.witness (-31 / 48) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLLRRLL : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-5 / 16), (-19 / 64), (9 / 16), (37 / 64), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-9 / 64), (-1 / 8), (-5 / 16), (-19 / 64), (9 / 16), (37 / 64), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-125 / 192) true)
                (Tree.witness (-55 / 192) true))
              (Tree.split
                (Tree.witness (-125 / 192) true)
                (Tree.witness (-55 / 192) true)))
            (Tree.witness (-31 / 48) true))
          (Tree.witness (-31 / 48) true))
        (Tree.witness (-125 / 192) true)))
    (Tree.split
      (Tree.witness (-127 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-31 / 48) true)
                (Tree.witness (-55 / 192) true))
              (Tree.split
                (Tree.witness (-31 / 48) true)
                (Tree.witness (-55 / 192) true)))
            (Tree.split
              (Tree.witness (-41 / 64) true)
              (Tree.split
                (Tree.witness (-21 / 32) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-55 / 192) true)
                    (Tree.witness (-125 / 192) true))
                  (Tree.witness (-125 / 192) true)))))
          (Tree.split
            (Tree.split
              (Tree.witness (-31 / 48) true)
              (Tree.split
                (Tree.witness (-127 / 192) true)
                (Tree.witness (48 / 11) true)))
            (Tree.witness (-21 / 32) true)))
        (Tree.witness (-41 / 64) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLLRRLR : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-9 / 64), (-1 / 8), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLLRRL : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-5 / 16), (-19 / 64), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-9 / 64), (-1 / 8), (-5 / 16), (-19 / 64), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 2 = (⟨(-9 / 64), (-1 / 8), (-5 / 16), (-19 / 64), (9 / 16), (37 / 64), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-9 / 64), (-1 / 8), (-5 / 16), (-19 / 64), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 2 = (⟨(-9 / 64), (-1 / 8), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-9 / 64), (-1 / 8), (-5 / 16), (-19 / 64), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLLRRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192 / 43) true)
      (Tree.split
        (Tree.witness (-2 / 3) true)
        (Tree.witness (192 / 43) true)))
    (Tree.witness (-21 / 32) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLLRRR : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-19 / 64), (-9 / 32), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-9 / 64), (-1 / 8), (-19 / 64), (-9 / 32), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLLRR : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-9 / 64), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 1 = (⟨(-9 / 64), (-1 / 8), (-5 / 16), (-19 / 64), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-9 / 64), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 1 = (⟨(-9 / 64), (-1 / 8), (-19 / 64), (-9 / 32), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-9 / 64), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 0 = (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 0 = (⟨(-9 / 64), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (5 / 16), (3 / 8)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (5 / 16), (3 / 8)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (5 / 16), (3 / 8)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLLR)

public theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLL_checked : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (5 / 16), (3 / 8)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLL
private def cover7LRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (169 / 192) false)
        (Tree.split
          (Tree.witness (175 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (32) true)
                (Tree.witness (77 / 96) false))
              (Tree.witness (51 / 64) false))
            (Tree.split
              (Tree.split
                (Tree.witness (24) true)
                (Tree.witness (51 / 64) false))
              (Tree.witness (151 / 192) false)))))
      (Tree.witness (53 / 64) false))
    (Tree.witness (53 / 64) false))

private theorem cover7LRRRLL : Exterior false false false (⟨(-1), (-1 / 2), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false false false (⟨(-1), (-1 / 2), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 cover7LRRRLLTree (by decide +kernel)

private def cover7LRRRLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (173 / 192) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (187 / 192) false)
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (43 / 48) false))
        (Tree.witness (43 / 48) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (41 / 48) false)
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (27 / 32) false))
        (Tree.witness (161 / 192) false))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (163 / 192) false)
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (5 / 6) false)))))

private theorem cover7LRRRLRLLL : Exterior false false false (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) 4 cover7LRRRLRLLLTree (by decide +kernel)

private def cover7LRRRLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (96) true)
          (Tree.witness (7 / 8) false))
        (Tree.witness (7 / 8) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (96) true)
                  (Tree.witness (175 / 192) false))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (-64 / 21) false)
                    (Tree.witness (175 / 192) false))))
              (Tree.split
                (Tree.witness (32) true)
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (192) true)
                (Tree.split
                  (Tree.witness (64) true)
                  (Tree.witness (-192 / 61) false)))
              (Tree.witness (32) true)))
          (Tree.split
            (Tree.witness (175 / 192) false)
            (Tree.split
              (Tree.witness (-43 / 96) true)
              (Tree.split
                (Tree.witness (169 / 192) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (1 / 8) false)
                    (Tree.witness (-25 / 48) true))
                  (Tree.witness (7 / 8) false))))))
        (Tree.split
          (Tree.split
            (Tree.witness (175 / 192) false)
            (Tree.split
              (Tree.witness (-96 / 31) false)
              (Tree.split
                (Tree.witness (7 / 8) false)
                (Tree.witness (-96 / 29) false))))
          (Tree.witness (167 / 192) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (12) true)
          (Tree.witness (157 / 192) false))
        (Tree.witness (155 / 192) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (96 / 5) true)
              (Tree.witness (11 / 96) false)))
          (Tree.split
            (Tree.witness (5 / 48) false)
            (Tree.split
              (Tree.split
                (Tree.witness (163 / 192) false)
                (Tree.witness (19 / 192) false))
              (Tree.witness (5 / 64) false))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (41 / 48) false)
              (Tree.split
                (Tree.witness (19 / 24) false)
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (192 / 17) true))
          (Tree.witness (155 / 192) false)))))

private theorem cover7LRRRLRLLR : Exterior false false false (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) 4 cover7LRRRLRLLRTree (by decide +kernel)


private theorem cover7LRRRLRLL : Exterior false false false (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover7LRRRLRLLL) (hr.symm ▸ cover7LRRRLRLLR)

private def cover7LRRRLRLRTree : Tree :=
  (Tree.witness (7 / 8) false)

private theorem cover7LRRRLRLR : Exterior false false false (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) 3 cover7LRRRLRLRTree (by decide +kernel)


private theorem cover7LRRRLRL : Exterior false false false (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover7LRRRLRLL) (hr.symm ▸ cover7LRRRLRLR)

private def cover7LRRRLRRTree : Tree :=
  (Tree.witness (7 / 8) false)

private theorem cover7LRRRLRR : Exterior false false false (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 cover7LRRRLRRTree (by decide +kernel)


private theorem cover7LRRRLR : Exterior false false false (⟨(-1 / 2), (0), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 2), (0), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover7LRRRLRL) (hr.symm ▸ cover7LRRRLRR)


private theorem cover7LRRRL : Exterior false false false (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(-1 / 2), (0), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover7LRRRLL) (hr.symm ▸ cover7LRRRLR)

private def cover7LRRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-11 / 48) true)
              (Tree.split
                (Tree.witness (-19 / 96) true)
                (Tree.witness (-15 / 64) true)))
            (Tree.split
              (Tree.witness (-5 / 24) true)
              (Tree.witness (55 / 64) false)))
          (Tree.split
            (Tree.witness (-11 / 48) true)
            (Tree.split
              (Tree.witness (-43 / 192) true)
              (Tree.witness (55 / 64) false))))
        (Tree.witness (-1 / 4) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-23 / 96) true)
                (Tree.split
                  (Tree.witness (96 / 5) true)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (19 / 24) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (3 / 4) false))
                      (Tree.witness (3 / 4) false))
                    (Tree.witness (19 / 24) false))
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (25 / 32) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (48 / 5) true))
              (Tree.witness (37 / 48) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-49 / 192) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (37 / 48) false)
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.split
              (Tree.split
                (Tree.witness (-11 / 48) true)
                (Tree.witness (192 / 19) true))
              (Tree.witness (145 / 192) false))))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (167 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (11 / 12) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (169 / 192) false))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (57 / 64) false))))
      (Tree.split
        (Tree.witness (37 / 48) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (71 / 96) false)))
          (Tree.witness (-5 / 16) true)))))

private theorem cover7LRRRRLL : Exterior false false false (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 cover7LRRRRLLTree (by decide +kernel)

private def cover7LRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (167 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-47 / 192) true)
              (Tree.witness (85 / 96) false))
            (Tree.split
              (Tree.witness (-47 / 192) true)
              (Tree.witness (27 / 32) false)))
          (Tree.witness (-49 / 192) true)))
      (Tree.split
        (Tree.witness (3 / 4) false)
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.witness (79 / 96) false))

private theorem cover7LRRRRLR : Exterior false false false (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 cover7LRRRRLRTree (by decide +kernel)


private theorem cover7LRRRRL : Exterior false false false (⟨(-1), (-1 / 2), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1), (-1 / 2), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover7LRRRRLL) (hr.symm ▸ cover7LRRRRLR)

private def cover7LRRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-41 / 192) true)
          (Tree.witness (19 / 192) false))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-49 / 192) true)
                (Tree.witness (192 / 23) true))
              (Tree.split
                (Tree.witness (25 / 32) false)
                (Tree.witness (143 / 192) false))))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (19 / 192) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (8) true)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (5 / 64) false))))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (17 / 192) false)
            (Tree.witness (13 / 16) false))
          (Tree.witness (17 / 192) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (169 / 192) false)))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (83 / 96) false)
                    (Tree.witness (5 / 192) false))
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (5 / 192) false)))
                (Tree.witness (-1638027 / 6250000) true))))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-19 / 64) true)
              (Tree.witness (17 / 24) false))
            (Tree.witness (17 / 24) false))
          (Tree.split
            (Tree.witness (5 / 192) false)
            (Tree.witness (73 / 96) false)))
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover7LRRRRRL : Exterior false false false (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 cover7LRRRRRLTree (by decide +kernel)

private def cover7LRRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-11 / 48) true)
              (Tree.witness (13 / 16) false))
            (Tree.witness (27 / 32) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 64) true)
                (Tree.witness (-15 / 64) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (5 / 48) false)
                  (Tree.witness (-11 / 48) true))
                (Tree.witness (17 / 192) false)))
            (Tree.split
              (Tree.witness (-5 / 24) true)
              (Tree.witness (5 / 6) false))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (71 / 96) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (37 / 48) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (71 / 96) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (3 / 4) false))
            (Tree.witness (35 / 48) false)))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (77 / 96) false)
        (Tree.split
          (Tree.witness (41 / 48) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (59 / 64) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (85 / 96) false))
            (Tree.witness (43 / 48) false))))
      (Tree.split
        (Tree.witness (45 / 64) false)
        (Tree.witness (-29 / 96) true))))

private theorem cover7LRRRRRR : Exterior false false false (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 cover7LRRRRRRTree (by decide +kernel)


private theorem cover7LRRRRR : Exterior false false false (⟨(-1 / 2), (0), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 2), (0), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover7LRRRRRL) (hr.symm ▸ cover7LRRRRRR)


private theorem cover7LRRRR : Exterior false false false (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(-1 / 2), (0), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover7LRRRRL) (hr.symm ▸ cover7LRRRRR)


private theorem cover7LRRR : Exterior false false false (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover7LRRRL) (hr.symm ▸ cover7LRRRR)

public theorem cover7LRRR_checked : Exterior false false false (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) := cover7LRRR

end CFM.Six.PhaseCover
