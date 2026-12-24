module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover5LLRLRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-43 / 192) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-64 / 29) true)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.witness (16 / 7) false)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (24 / 11) false))))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (64 / 29) false)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-7 / 24) true)
                    (Tree.witness (192 / 89) false))
                  (Tree.witness (-61 / 192) true))
                (Tree.witness (-1638027 / 6250000) true))))))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRLRLLL : Exterior false true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 cover5LLRLRLLLTree (by decide +kernel)

private def cover5LLRLRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-50000000 / 18699419) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 83) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-50000000 / 18699419) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-3 / 8) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-24 / 11) true)
                  (Tree.split
                    (Tree.witness (-192 / 89) true)
                    (Tree.split
                      (Tree.witness (24 / 11) false)
                      (Tree.witness (-192 / 85) true))))
                (Tree.witness (-35 / 96) true)))
            (Tree.split
              (Tree.witness (-77 / 192) true)
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.witness (-17 / 48) true)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-16 / 7) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-96 / 43) true)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 83) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (-16 / 7) true))
                      (Tree.witness (-25 / 64) true)))
                  (Tree.witness (-77 / 192) true))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.witness (-83 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-32 / 13) true)
                  (Tree.witness (-29 / 64) true))
                (Tree.witness (-83 / 192) true))))))
      (Tree.witness (-25 / 64) true)))

private theorem cover5LLRLRLLR : Exterior false true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) 3 cover5LLRLRLLRTree (by decide +kernel)


private theorem cover5LLRLRLL : Exterior false true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover5LLRLRLLL) (hr.symm ▸ cover5LLRLRLLR)

private def cover5LLRLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (24 / 11) false)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 29) false)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (96 / 7) true)))
                (Tree.witness (-1638027 / 6250000) true)))))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (192 / 19) true))
            (Tree.witness (-21 / 64) true))))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.split
        (Tree.witness (64 / 29) false)
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 43) false)
            (Tree.split
              (Tree.witness (-35 / 96) true)
              (Tree.witness (48 / 23) false)))
          (Tree.split
            (Tree.witness (192 / 19) true)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 17) true)
                (Tree.witness (-23 / 64) true))
              (Tree.witness (8) true)))))
      (Tree.witness (24 / 13) false)))

private theorem cover5LLRLRLRL : Exterior false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 cover5LLRLRLRLTree (by decide +kernel)

private def cover5LLRLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-3 / 8) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (145 / 192) false))
                (Tree.witness (-17 / 48) true))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-35 / 96) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (73 / 96) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (32 / 3) true))
                    (Tree.split
                      (Tree.witness (35 / 48) false)
                      (Tree.split
                        (Tree.witness (143 / 192) false)
                        (Tree.witness (-35 / 96) true)))))
                (Tree.split
                  (Tree.witness (-25 / 64) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-17 / 48) true)
                      (Tree.witness (192 / 17) true))
                    (Tree.witness (47 / 64) false))))
              (Tree.witness (-73 / 192) true)))
          (Tree.split
            (Tree.witness (137 / 192) false)
            (Tree.split
              (Tree.witness (35 / 48) false)
              (Tree.witness (-25 / 64) true)))))
      (Tree.witness (-71 / 192) true))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRLRLRRL : Exterior false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 cover5LLRLRLRRLTree (by decide +kernel)

private def cover5LLRLRLRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 41) false)
            (Tree.witness (-79 / 192) true))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (192 / 89) false))
      (Tree.split
        (Tree.witness (-5 / 12) true)
        (Tree.split
          (Tree.split
            (Tree.witness (24 / 11) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-85 / 192) true)
                  (Tree.witness (-50000000 / 18699419) true))
                (Tree.witness (-48 / 19) true))
              (Tree.split
                (Tree.witness (32 / 15) false)
                (Tree.split
                  (Tree.witness (-15 / 32) true)
                  (Tree.witness (-192 / 77) true)))))
          (Tree.witness (192 / 91) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (24 / 11) false)
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 11) true)
                (Tree.witness (-79 / 192) true))
              (Tree.witness (48 / 5) true)))
          (Tree.witness (48 / 23) false))
        (Tree.witness (192 / 91) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 85) false)
                (Tree.split
                  (Tree.witness (-79 / 192) true)
                  (Tree.witness (16 / 7) false)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (143 / 192) false)
                    (Tree.witness (24 / 11) false))
                  (Tree.witness (24 / 11) false))
                (Tree.split
                  (Tree.witness (23 / 32) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (96 / 43) false)
                      (Tree.witness (3 / 4) false))
                    (Tree.witness (64 / 29) false)))))
            (Tree.split
              (Tree.witness (-41 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (35 / 48) false)
                  (Tree.witness (192 / 23) true))
                (Tree.split
                  (Tree.witness (17 / 24) false)
                  (Tree.split
                    (Tree.witness (71 / 96) false)
                    (Tree.split
                      (Tree.witness (32 / 15) false)
                      (Tree.witness (-43 / 96) true)))))))
          (Tree.split
            (Tree.witness (192 / 91) false)
            (Tree.witness (-27 / 64) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 15) false)
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 15) false)
                (Tree.split
                  (Tree.witness (-15 / 32) true)
                  (Tree.witness (64 / 31) false)))
              (Tree.split
                (Tree.witness (8) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (64 / 7) true)
                    (Tree.witness (192 / 91) false))
                  (Tree.witness (64 / 9) true)))))
          (Tree.witness (192 / 91) false)))))

private theorem cover5LLRLRLRRRLL : Exterior false true false (⟨(-1), (-3 / 4), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1), (-3 / 4), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 1 cover5LLRLRLRRRLLTree (by decide +kernel)

private def cover5LLRLRLRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-41 / 96) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 91) false)
                (Tree.witness (-41 / 96) true))
              (Tree.split
                (Tree.witness (96 / 13) true)
                (Tree.witness (-5 / 12) true)))
            (Tree.witness (-7 / 16) true))
          (Tree.witness (-5 / 12) true)))
      (Tree.witness (-7 / 16) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-27 / 64) true)
              (Tree.witness (192 / 19) true))
            (Tree.witness (-41 / 96) true))
          (Tree.witness (-5 / 12) true))
        (Tree.split
          (Tree.witness (8) true)
          (Tree.witness (192 / 95) false)))
      (Tree.split
        (Tree.witness (-41 / 96) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-23 / 48) true)
              (Tree.witness (192 / 25) true))
            (Tree.witness (-95 / 192) true))
          (Tree.split
            (Tree.witness (192 / 95) false)
            (Tree.witness (-31 / 64) true))))))

private theorem cover5LLRLRLRRRLR : Exterior false true false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 1 cover5LLRLRLRRRLRTree (by decide +kernel)


private theorem cover5LLRLRLRRRL : Exterior false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 0 = (⟨(-1), (-3 / 4), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 0 = (⟨(-3 / 4), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover5LLRLRLRRRLL) (hr.symm ▸ cover5LLRLRLRRRLR)

private def cover5LLRLRLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-5 / 12) true)
      (Tree.witness (192 / 103) false))
    (Tree.witness (-27 / 64) true))

private theorem cover5LLRLRLRRRR : Exterior false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) :=
  check_sound false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 0 cover5LLRLRLRRRRTree (by decide +kernel)


private theorem cover5LLRLRLRRR : Exterior false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover5LLRLRLRRRL) (hr.symm ▸ cover5LLRLRLRRRR)


private theorem cover5LLRLRLRR : Exterior false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover5LLRLRLRRL) (hr.symm ▸ cover5LLRLRLRRR)


private theorem cover5LLRLRLR : Exterior false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover5LLRLRLRL) (hr.symm ▸ cover5LLRLRLRR)


private theorem cover5LLRLRL : Exterior false true false (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover5LLRLRLL) (hr.symm ▸ cover5LLRLRLR)

private def cover5LLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-1638027 / 6250000) true)
                            (Tree.witness (64 / 9) true))
                          (Tree.witness (-1638027 / 6250000) true))))
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-27 / 64) true))))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.witness (-77 / 192) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (96 / 13) true))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (64 / 9) true)
                      (Tree.witness (-83 / 192) true))
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.split
                (Tree.witness (64 / 7) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (64 / 7) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (96 / 13) true))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (8) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (8) true)
                          (Tree.witness (-83 / 192) true))
                        (Tree.witness (8) true)))
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-85 / 192) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (48 / 5) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (192 / 25) true))
                (Tree.split
                  (Tree.witness (-83 / 192) true)
                  (Tree.split
                    (Tree.witness (64 / 9) true)
                    (Tree.witness (-7 / 16) true))))))
          (Tree.witness (-65 / 192) true)))
      (Tree.split
        (Tree.witness (-13 / 32) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-29 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-85 / 192) true)
                  (Tree.split
                    (Tree.witness (-91 / 192) true)
                    (Tree.witness (-15 / 32) true)))
                (Tree.witness (-91 / 192) true)))
            (Tree.witness (-23 / 48) true))
          (Tree.witness (-89 / 192) true)))))

private theorem cover5LLRLRR : Exterior false true false (⟨(-1 / 2), (0), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (0), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 cover5LLRLRRTree (by decide +kernel)


private theorem cover5LLRLR : Exterior false true false (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(-1 / 2), (0), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover5LLRLRL) (hr.symm ▸ cover5LLRLRR)

public theorem cover5LLRLR_checked : Exterior false true false (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := cover5LLRLR
private def cover5LLRRRRRLRLRLRLLLLRLRRRRLLTree : Tree :=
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
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false)))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (1 / 8), (3 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (1 / 8), (3 / 16)⟩ : Box) 0 cover5LLRRRRRLRLRLRLLLLRLRRRRLLTree (by decide +kernel)

public theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLL_checked : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (1 / 8), (3 / 16)⟩ : Box) := cover5LLRRRRRLRLRLRLLLLRLRRRRLL
private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRRLTree : Tree :=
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
                  (Tree.witness (31 / 192) false)
                  (Tree.witness (-50000000 / 18699419) true)))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false))))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRRL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (3 / 16), (7 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (3 / 16), (7 / 32)⟩ : Box) 0 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRRRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.witness (-50000000 / 18699419) true))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRRRLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-27 / 64), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-27 / 64), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 2 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRRRLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-25 / 96) true)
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
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.split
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
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (25000000 / 5300587) true)))))))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (25000000 / 5300587) true))
                        (Tree.witness (15679283 / 100000000) false))))
                  (Tree.witness (15679283 / 100000000) false))))))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRRRLRL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 3 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRRRLRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRRRLRRLLLLTree : Tree :=
  (Tree.witness (-50000000 / 18699419) true)

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRRRLRRLLLL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-27 / 64), (-53 / 128), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-27 / 64), (-53 / 128), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) 2 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRRRLRRLLLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRRRLRRLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 73) true)
                (Tree.split
                  (Tree.witness (-192 / 73) true)
                  (Tree.split
                    (Tree.witness (-192 / 73) true)
                    (Tree.witness (24 / 5) true))))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (-192 / 73) true)
                  (Tree.witness (15679283 / 100000000) false))))
            (Tree.witness (-50000000 / 18699419) true)))
        (Tree.split
          (Tree.witness (-192 / 73) true)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-192 / 73) true))))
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
                    (Tree.witness (-192 / 73) true)
                    (Tree.witness (24 / 5) true)))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-50000000 / 18699419) true)))
        (Tree.split
          (Tree.witness (-192 / 73) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 73) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.witness (31 / 192) false)
                    (Tree.witness (24 / 5) true)))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 73) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-192 / 73) true)))))
              (Tree.split
                (Tree.witness (-192 / 73) true)
                (Tree.split
                  (Tree.witness (-25 / 96) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-50000000 / 18699419) true))))))))))
    (Tree.split
      (Tree.witness (31 / 192) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 73) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-50000000 / 18699419) true)))
        (Tree.split
          (Tree.witness (-192 / 73) true)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-192 / 73) true))))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRRRLRRLLLRL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-53 / 128), (-13 / 32), (31 / 64), (63 / 128), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-53 / 128), (-13 / 32), (31 / 64), (63 / 128), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) 3 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRRRLRRLLLRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRRRLRRLLLRRTree : Tree :=
  (Tree.witness (-50000000 / 18699419) true)

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRRRLRRLLLRR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-53 / 128), (-13 / 32), (63 / 128), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-53 / 128), (-13 / 32), (63 / 128), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) 3 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRRRLRRLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRRRLRRLLLR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-53 / 128), (-13 / 32), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-53 / 128), (-13 / 32), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) 2 = (⟨(-3 / 16), (-23 / 128), (-53 / 128), (-13 / 32), (31 / 64), (63 / 128), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-53 / 128), (-13 / 32), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) 2 = (⟨(-3 / 16), (-23 / 128), (-53 / 128), (-13 / 32), (63 / 128), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-53 / 128), (-13 / 32), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRRRLRRLLLRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRRRLRRLLLRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRRRLRRLLL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) 1 = (⟨(-3 / 16), (-23 / 128), (-27 / 64), (-53 / 128), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) 1 = (⟨(-3 / 16), (-23 / 128), (-53 / 128), (-13 / 32), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRRRLRRLLLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRRRLRRLLLR)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRRRLRRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (-192 / 73) true)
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
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-192 / 73) true))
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
                        (Tree.witness (31 / 192) false)
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (-115 / 192) true)))
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.split
                          (Tree.witness (24 / 5) true)
                          (Tree.witness (-192 / 73) true)))
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (24 / 5) true)
                            (Tree.witness (15679283 / 100000000) false))
                          (Tree.split
                            (Tree.split
                              (Tree.witness (15679283 / 100000000) false)
                              (Tree.witness (-1638027 / 6250000) true))
                            (Tree.witness (15679283 / 100000000) false))))))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (-192 / 73) true)))
                      (Tree.witness (15679283 / 100000000) false))))))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-29 / 48) true)
          (Tree.split
            (Tree.witness (-192 / 73) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-192 / 73) true)
                        (Tree.witness (-60607241 / 100000000) true))
                      (Tree.witness (15679283 / 100000000) false)))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-60607241 / 100000000) true)))))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.witness (15679283 / 100000000) false))))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRRRLRRLLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) 1 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRRRLRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRRRLRRLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) 0 = (⟨(-3 / 16), (-23 / 128), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) 0 = (⟨(-23 / 128), (-11 / 64), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRRRLRRLLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRRRLRRLLR)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRRRLRRLRTree : Tree :=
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
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-50000000 / 18699419) true)))
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-192 / 73) true))))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 73) true)
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-50000000 / 18699419) true))))
            (Tree.witness (-1638027 / 6250000) true))))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRRRLRRLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 0 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRRRLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRRRLRRL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRRRLRRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRRRLRRLR)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRRRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.witness (31 / 192) false)
          (Tree.witness (-50000000 / 18699419) true)))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true)))))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRRRLRRR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 4 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRRRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRRRLRR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 3 = (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 3 = (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRRRLRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRRRLRRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRRRLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 2 = (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 2 = (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRRRLRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRRRLRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRRRL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 1 = (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-27 / 64), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 1 = (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRRRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRRRLR)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRRRRTree : Tree :=
  (Tree.split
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
        (Tree.witness (15679283 / 100000000) false)))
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
              (Tree.witness (-1638027 / 6250000) true)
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
                            (Tree.split
                              (Tree.witness (15679283 / 100000000) false)
                              (Tree.witness (-1638027 / 6250000) true)))
                          (Tree.split
                            (Tree.split
                              (Tree.witness (-60607241 / 100000000) true)
                              (Tree.witness (-1638027 / 6250000) true))
                            (Tree.split
                              (Tree.witness (15679283 / 100000000) false)
                              (Tree.witness (-1638027 / 6250000) true)))))
                      (Tree.split
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (-192 / 73) true))
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (-60607241 / 100000000) true))))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true)))))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (15679283 / 100000000) false))))))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRRRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 1 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRRR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 0 = (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 0 = (⟨(-11 / 64), (-5 / 32), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRRRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRRR)

public theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRR_checked : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) := cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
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
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true)))))
        (Tree.witness (15679283 / 100000000) false)))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLRLL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-50000000 / 18699419) true))
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-17 / 64) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.split
                          (Tree.witness (-60607241 / 100000000) true)
                          (Tree.witness (-1638027 / 6250000) true)))
                      (Tree.witness (-60607241 / 100000000) true)))
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true))))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-60607241 / 100000000) true)
                          (Tree.witness (-1638027 / 6250000) true))
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (-60607241 / 100000000) true)))
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true)))))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true))))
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
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLRLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-99 / 256), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-99 / 256), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) 2 = (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-99 / 256), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) 2 = (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-99 / 256), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLRRTree : Tree :=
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
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.split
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
                          (Tree.witness (15679283 / 100000000) false))
                        (Tree.witness (-60607241 / 100000000) true))
                      (Tree.witness (-60607241 / 100000000) true))))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (15679283 / 100000000) false)
                            (Tree.witness (-1638027 / 6250000) true))
                          (Tree.witness (15679283 / 100000000) false)))
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.split
                          (Tree.witness (-60607241 / 100000000) true)
                          (Tree.split
                            (Tree.witness (15679283 / 100000000) false)
                            (Tree.split
                              (Tree.witness (25000000 / 5300587) true)
                              (Tree.witness (15679283 / 100000000) false))))))
                    (Tree.witness (15679283 / 100000000) false)))))
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (25000000 / 5300587) true)))))
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-60607241 / 100000000) true)))))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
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
                        (Tree.witness (-60607241 / 100000000) true))
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (15679283 / 100000000) false)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) 1 = (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-99 / 256), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) 1 = (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLRR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLR_checked : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-192 / 149) false))
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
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
                  (Tree.witness (192 / 41) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-50000000 / 38852541) false))))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (-17 / 64) true))
        (Tree.witness (-192 / 149) false)))
    (Tree.split
      (Tree.witness (192 / 41) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.witness (-48 / 37) false))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRLLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRLLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (192 / 41) true)))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-17 / 64) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 149) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-192 / 149) false)
              (Tree.split
                (Tree.witness (192 / 41) true)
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
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-39 / 64) true)))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-39 / 64) true)))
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
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.witness (-39 / 64) true)
              (Tree.witness (192 / 41) true)))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-17 / 64) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true)))))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRLLRLLL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (133 / 256), (267 / 512), (75 / 128), (301 / 512), (17 / 64), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (133 / 256), (267 / 512), (75 / 128), (301 / 512), (17 / 64), (69 / 256)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRLLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRLLRLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (-48 / 37) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-48 / 37) false)))
              (Tree.witness (192 / 41) true)))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 149) false)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (-39 / 64) true)))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-48 / 37) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-192 / 149) false))
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.witness (-48 / 37) false))))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (-192 / 149) false)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (192 / 41) true))))
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-50000000 / 38852541) false))))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRLLRLLRLL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-97 / 256), (-193 / 512), (133 / 256), (267 / 512), (301 / 512), (151 / 256), (17 / 64), (137 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-181 / 1024), (-97 / 256), (-193 / 512), (133 / 256), (267 / 512), (301 / 512), (151 / 256), (17 / 64), (137 / 512)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRLLRLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRLLRLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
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
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-39 / 64) true))))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 149) false)
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 149) false)
          (Tree.witness (-39 / 64) true))
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRLLRLLRLRL : Exterior false true false (⟨(-181 / 1024), (-45 / 256), (-97 / 256), (-387 / 1024), (133 / 256), (267 / 512), (301 / 512), (151 / 256), (17 / 64), (137 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-181 / 1024), (-45 / 256), (-97 / 256), (-387 / 1024), (133 / 256), (267 / 512), (301 / 512), (151 / 256), (17 / 64), (137 / 512)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRLLRLLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRLLRLLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-39 / 64) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-17 / 64) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-39 / 64) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-39 / 64) true)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.split
                (Tree.witness (-39 / 64) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.split
              (Tree.split
                (Tree.witness (-39 / 64) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (192 / 41) true)))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-39 / 64) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-39 / 64) true)))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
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
              (Tree.witness (-39 / 64) true)))
          (Tree.split
            (Tree.witness (-17 / 64) true)
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRLLRLLRLRR : Exterior false true false (⟨(-181 / 1024), (-45 / 256), (-387 / 1024), (-193 / 512), (133 / 256), (267 / 512), (301 / 512), (151 / 256), (17 / 64), (137 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-181 / 1024), (-45 / 256), (-387 / 1024), (-193 / 512), (133 / 256), (267 / 512), (301 / 512), (151 / 256), (17 / 64), (137 / 512)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRLLRLLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRLLRLLRLR : Exterior false true false (⟨(-181 / 1024), (-45 / 256), (-97 / 256), (-193 / 512), (133 / 256), (267 / 512), (301 / 512), (151 / 256), (17 / 64), (137 / 512)⟩ : Box) := by
  have hl : left (⟨(-181 / 1024), (-45 / 256), (-97 / 256), (-193 / 512), (133 / 256), (267 / 512), (301 / 512), (151 / 256), (17 / 64), (137 / 512)⟩ : Box) 1 = (⟨(-181 / 1024), (-45 / 256), (-97 / 256), (-387 / 1024), (133 / 256), (267 / 512), (301 / 512), (151 / 256), (17 / 64), (137 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-181 / 1024), (-45 / 256), (-97 / 256), (-193 / 512), (133 / 256), (267 / 512), (301 / 512), (151 / 256), (17 / 64), (137 / 512)⟩ : Box) 1 = (⟨(-181 / 1024), (-45 / 256), (-387 / 1024), (-193 / 512), (133 / 256), (267 / 512), (301 / 512), (151 / 256), (17 / 64), (137 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-181 / 1024), (-45 / 256), (-97 / 256), (-193 / 512), (133 / 256), (267 / 512), (301 / 512), (151 / 256), (17 / 64), (137 / 512)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRLLRLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRLLRLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRLLRLLRL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (133 / 256), (267 / 512), (301 / 512), (151 / 256), (17 / 64), (137 / 512)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (133 / 256), (267 / 512), (301 / 512), (151 / 256), (17 / 64), (137 / 512)⟩ : Box) 0 = (⟨(-91 / 512), (-181 / 1024), (-97 / 256), (-193 / 512), (133 / 256), (267 / 512), (301 / 512), (151 / 256), (17 / 64), (137 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (133 / 256), (267 / 512), (301 / 512), (151 / 256), (17 / 64), (137 / 512)⟩ : Box) 0 = (⟨(-181 / 1024), (-45 / 256), (-97 / 256), (-193 / 512), (133 / 256), (267 / 512), (301 / 512), (151 / 256), (17 / 64), (137 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (133 / 256), (267 / 512), (301 / 512), (151 / 256), (17 / 64), (137 / 512)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRLLRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRLLRLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRLLRLLRRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRLLRLLRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (133 / 256), (267 / 512), (301 / 512), (151 / 256), (137 / 512), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (133 / 256), (267 / 512), (301 / 512), (151 / 256), (137 / 512), (69 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRLLRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRLLRLLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (133 / 256), (267 / 512), (301 / 512), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (133 / 256), (267 / 512), (301 / 512), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) 4 = (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (133 / 256), (267 / 512), (301 / 512), (151 / 256), (17 / 64), (137 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (133 / 256), (267 / 512), (301 / 512), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) 4 = (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (133 / 256), (267 / 512), (301 / 512), (151 / 256), (137 / 512), (69 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (133 / 256), (267 / 512), (301 / 512), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRLLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRLLRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRLLRLL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (133 / 256), (267 / 512), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (133 / 256), (267 / 512), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) 3 = (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (133 / 256), (267 / 512), (75 / 128), (301 / 512), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (133 / 256), (267 / 512), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) 3 = (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (133 / 256), (267 / 512), (301 / 512), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (133 / 256), (267 / 512), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRLLRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (-17 / 64) true)
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-48 / 37) false)))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-17 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true)))))))
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-50000000 / 38852541) false)))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-17 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-1638027 / 6250000) true))))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRLLRLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (267 / 512), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (267 / 512), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRLLRL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) 2 = (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (133 / 256), (267 / 512), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) 2 = (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (267 / 512), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192 / 41) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (192 / 41) true))))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (192 / 41) true)))
              (Tree.witness (-39 / 64) true))
            (Tree.witness (-39 / 64) true)))
        (Tree.witness (192 / 41) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-48 / 37) false))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (25000000 / 5300587) true))))
      (Tree.split
        (Tree.witness (-39 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-192 / 149) false))
            (Tree.witness (192 / 41) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-17 / 64) true)
                        (Tree.witness (-60607241 / 100000000) true))
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.split
                (Tree.witness (-39 / 64) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (-17 / 64) true)
                    (Tree.witness (-60607241 / 100000000) true)))))
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.witness (-60607241 / 100000000) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRLLRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRLLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) 1 = (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) 1 = (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) 0 = (⟨(-23 / 128), (-91 / 512), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) 0 = (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-17 / 64) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (69 / 256), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (69 / 256), (35 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (35 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (35 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (35 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRLR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRL_checked : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (35 / 128)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRL
private def cover5LLRRRRRRRLRLLRRLRLLRRRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-29 / 96) true)
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.witness (-59 / 192) true)
        (Tree.split
          (Tree.witness (64 / 15) true)
          (Tree.witness (-7 / 24) true)))))

private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) 0 cover5LLRRRRRRRLRLLRRLRLLRRRRLRTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLR_checked : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) := cover5LLRRRRRRRLRLLRRLRLLRRRRLR
private def cover5LLRRRRRRRLRLLRRLRRLLTree : Tree :=
  (Tree.witness (-192 / 143) false)

private theorem cover5LLRRRRRRRLRLLRRLRRLL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) 0 cover5LLRRRRRRRLRLLRRLRRLLTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLRRLRRLL_checked : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) := cover5LLRRRRRRRLRLLRRLRRLL
private def cover5LLRRRRRRRLRLLRRLRRLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-192 / 65) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 145) false)
          (Tree.split
            (Tree.witness (-48 / 35) false)
            (Tree.split
              (Tree.witness (-59 / 192) true)
              (Tree.split
                (Tree.witness (8 / 5) false)
                (Tree.witness (-96 / 71) false)))))
        (Tree.split
          (Tree.witness (-192 / 145) false)
          (Tree.split
            (Tree.witness (-96 / 71) false)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-7 / 24) true)
                (Tree.witness (-192 / 143) false))))))
      (Tree.witness (-96 / 73) false)))

private theorem cover5LLRRRRRRRLRLLRRLRRLRL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 1 cover5LLRRRRRRRLRLLRRLRRLRLTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLRRLRRLRL_checked : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := cover5LLRRRRRRRLRLLRRLRRLRL
private def cover5LLRRRRRRRLRLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (13 / 96) false)))
      (Tree.witness (1 / 8) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 17) true)
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-19 / 64) true)
              (Tree.witness (-64 / 23) true)))
          (Tree.split
            (Tree.witness (-64 / 23) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (11 / 96) false)
                  (Tree.witness (-65 / 192) true))
                (Tree.witness (11 / 96) false))
              (Tree.witness (-48 / 17) true)))))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-48 / 17) true)))
          (Tree.witness (23 / 192) false)))))

private theorem cover5LLRRRRRRRLRLLRRRL : Exterior false true false (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) 2 cover5LLRRRRRRRLRLLRRRLTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLRRRL_checked : Exterior false true false (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) := cover5LLRRRRRRRLRLLRRRL
private def cover5LLRRRRRRRLRRLRRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (1 / 8) false)
        (Tree.witness (-45 / 64) true))
      (Tree.witness (-137 / 192) true))
    (Tree.witness (-23 / 32) true))

private theorem cover5LLRRRRRRRLRRLRRRLLLL : Exterior false true false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) 0 cover5LLRRRRRRRLRRLRRRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRRLRRRLLLRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (64 / 15) true)
    (Tree.split
      (Tree.witness (25 / 192) false)
      (Tree.witness (96 / 23) true)))

private theorem cover5LLRRRRRRRLRRLRRRLLLRLLL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (1 / 2), (9 / 16), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (1 / 2), (9 / 16), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 3 cover5LLRRRRRRRLRRLRRRLLLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRRLRRRLLLRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 43) true)
            (Tree.split
              (Tree.witness (1 / 8) false)
              (Tree.witness (48 / 11) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-67 / 96) true)
              (Tree.witness (48 / 11) true))
            (Tree.split
              (Tree.witness (-67 / 96) true)
              (Tree.split
                (Tree.witness (64 / 15) true)
                (Tree.witness (-131 / 192) true)))))
        (Tree.witness (192 / 43) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-43 / 64) true)
            (Tree.witness (7 / 64) false))
          (Tree.witness (-67 / 96) true))
        (Tree.witness (-45 / 64) true)))
    (Tree.split
      (Tree.witness (64 / 15) true)
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 15) true)
          (Tree.split
            (Tree.witness (96 / 23) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (64 / 15) true)
                    (Tree.witness (-65 / 96) true))
                  (Tree.witness (-131 / 192) true))
                (Tree.witness (-131 / 192) true))
              (Tree.witness (96 / 23) true))))
        (Tree.witness (192 / 43) true))))

private theorem cover5LLRRRRRRRLRRLRRRLLLRLLRL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (1 / 2)⟩ : Box) 4 cover5LLRRRRRRRLRRLRRRLLLRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRRLRRRLLLRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (25 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-67 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (64 / 15) true)
                      (Tree.witness (23 / 192) false))
                    (Tree.split
                      (Tree.witness (-43 / 64) true)
                      (Tree.witness (1 / 8) false)))
                  (Tree.witness (-43 / 64) true))
                (Tree.witness (-65 / 96) true)))
            (Tree.witness (23 / 192) false)))
        (Tree.split
          (Tree.witness (48 / 11) true)
          (Tree.witness (-67 / 96) true)))
      (Tree.witness (11 / 96) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (96 / 23) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 23) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (64 / 15) true)
                    (Tree.split
                      (Tree.witness (96 / 23) true)
                      (Tree.split
                        (Tree.witness (11 / 96) false)
                        (Tree.witness (96 / 23) true))))
                  (Tree.witness (64 / 15) true)))
              (Tree.witness (64 / 15) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 47) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (96 / 23) true)
                          (Tree.witness (11 / 96) false))
                        (Tree.witness (-55 / 192) true))
                      (Tree.split
                        (Tree.witness (11 / 96) false)
                        (Tree.witness (-7 / 24) true))))
                  (Tree.witness (64 / 15) true))
                (Tree.witness (23 / 192) false))
              (Tree.split
                (Tree.witness (96 / 23) true)
                (Tree.split
                  (Tree.witness (-59 / 192) true)
                  (Tree.witness (64 / 15) true))))))
        (Tree.witness (48 / 11) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (7 / 64) false)
              (Tree.witness (64 / 15) true))
            (Tree.witness (7 / 64) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (11 / 96) false)
                  (Tree.witness (-43 / 64) true))
                (Tree.witness (-65 / 96) true))
              (Tree.split
                (Tree.witness (192 / 47) true)
                (Tree.split
                  (Tree.witness (23 / 192) false)
                  (Tree.witness (64 / 15) true))))
            (Tree.split
              (Tree.witness (5 / 48) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-29 / 96) true)
                  (Tree.witness (96 / 23) true))
                (Tree.witness (5 / 48) false)))))
        (Tree.witness (192 / 47) true))))

private theorem cover5LLRRRRRRRLRRLRRRLLLRLLRR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 4 cover5LLRRRRRRRLRRLRRRLLLRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRRLRRRLLLRLLR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (9 / 16), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (9 / 16), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (9 / 16), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (9 / 16), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRRLRRRLLLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRRLLLRLLRR)


private theorem cover5LLRRRRRRRLRRLRRRLLLRLL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (1 / 2), (9 / 16), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (9 / 16), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRRLRRRLLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRRLLLRLLR)

private def cover5LLRRRRRRRLRRLRRRLLLRLRTree : Tree :=
  (Tree.witness (64 / 15) true)

private theorem cover5LLRRRRRRRLRRLRRRLLLRLR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 2 cover5LLRRRRRRRLRRLRRRLLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRRLRRRLLLRL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRRLRRRLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRRLLLRLR)

private def cover5LLRRRRRRRLRRLRRRLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (19 / 192) false)
          (Tree.split
            (Tree.witness (64 / 15) true)
            (Tree.witness (19 / 192) false)))
        (Tree.witness (19 / 192) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-45 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 15) true)
                  (Tree.witness (7 / 64) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-67 / 96) true)
                    (Tree.split
                      (Tree.witness (64 / 15) true)
                      (Tree.witness (-11 / 16) true)))
                  (Tree.split
                    (Tree.witness (-67 / 96) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (7 / 64) false)
                          (Tree.witness (-65 / 96) true))
                        (Tree.witness (-131 / 192) true))
                      (Tree.witness (-131 / 192) true)))))
              (Tree.witness (64 / 15) true))
            (Tree.witness (7 / 64) false)))
        (Tree.witness (11 / 96) false)))
    (Tree.split
      (Tree.witness (64 / 15) true)
      (Tree.witness (-45 / 64) true)))

private theorem cover5LLRRRRRRRLRRLRRRLLLRR : Exterior false true false (⟨(-1 / 16), (0), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 16), (0), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 1 cover5LLRRRRRRRLRRLRRRLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRRLRRRLLLR : Exterior false true false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 16), (0), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRRLRRRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRRLLLRR)


private theorem cover5LLRRRRRRRLRRLRRRLLL : Exterior false true false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRRLRRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRRLLLR)

private def cover5LLRRRRRRRLRRLRRRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (7 / 64) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (23 / 192) false)
                  (Tree.witness (192 / 43) true))
                (Tree.witness (5 / 48) false)))
            (Tree.witness (5 / 48) false))
          (Tree.split
            (Tree.split
              (Tree.witness (11 / 96) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (7 / 64) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (11 / 96) false))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (23 / 192) false)
                        (Tree.split
                          (Tree.witness (-7 / 24) true)
                          (Tree.split
                            (Tree.witness (-1638027 / 6250000) true)
                            (Tree.witness (192 / 47) true))))
                      (Tree.split
                        (Tree.witness (7 / 64) false)
                        (Tree.witness (-7 / 24) true))))
                  (Tree.split
                    (Tree.witness (64 / 15) true)
                    (Tree.split
                      (Tree.witness (96 / 23) true)
                      (Tree.split
                        (Tree.witness (11 / 96) false)
                        (Tree.witness (96 / 23) true)))))
                (Tree.witness (11 / 96) false)))
            (Tree.witness (11 / 96) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (48 / 11) true)
            (Tree.witness (23 / 192) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-45 / 64) true)
              (Tree.witness (64 / 15) true))
            (Tree.split
              (Tree.witness (7 / 64) false)
              (Tree.split
                (Tree.witness (192 / 47) true)
                (Tree.witness (5 / 48) false))))))
      (Tree.witness (5 / 48) false)))

private theorem cover5LLRRRRRRRLRRLRRRLLR : Exterior false true false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (7 / 8), (1), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (7 / 8), (1), (1 / 4), (1 / 2)⟩ : Box) 4 cover5LLRRRRRRRLRRLRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRRLRRRLL : Exterior false true false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (7 / 8), (1), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRRLRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRRLLR)

public theorem cover5LLRRRRRRRLRRLRRRLL_checked : Exterior false true false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) := cover5LLRRRRRRRLRRLRRRLL
private def cover7LLRLRRRRLRRRLLLRLRLLLLLTree : Tree :=
  (Tree.split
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
                    (Tree.witness (-19 / 64) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (7 / 64) false)
                          (Tree.witness (-29 / 96) true))
                        (Tree.witness (-55 / 192) true))
                      (Tree.split
                        (Tree.split
                          (Tree.witness (11 / 96) false)
                          (Tree.witness (-7 / 24) true))
                        (Tree.witness (11 / 96) false))))
                  (Tree.witness (5 / 48) false))
                (Tree.witness (-59 / 192) true))
              (Tree.split
                (Tree.witness (7 / 64) false)
                (Tree.witness (-1638027 / 6250000) true)))))
        (Tree.witness (5 / 48) false))
      (Tree.witness (-31 / 96) true))
    (Tree.split
      (Tree.witness (7 / 64) false)
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover7LLRLRRRRLRRRLLLRLRLLLLL : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 3 cover7LLRLRRRRLRRRLLLRLRLLLLLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRLLLRLRLLLLRLLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-19 / 64) true)
    (Tree.split
      (Tree.split
        (Tree.witness (-32 / 23) false)
        (Tree.witness (-61 / 192) true))
      (Tree.split
        (Tree.witness (-32 / 23) false)
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover7LLRLRRRRLRRRLLLRLRLLLLRLLLL : Exterior false false false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (11 / 16), (3 / 4), (-1), (-15 / 16), (1 / 2), (9 / 16)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (11 / 16), (3 / 4), (-1), (-15 / 16), (1 / 2), (9 / 16)⟩ : Box) 2 cover7LLRLRRRRLRRRLLLRLRLLLLRLLLLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRLLLRLRLLLLRLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-55 / 192) true)
            (Tree.witness (-192 / 137) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 137) false)
                  (Tree.witness (-45 / 64) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-19 / 64) true)
                    (Tree.split
                      (Tree.witness (-7 / 24) true)
                      (Tree.witness (-24 / 17) false)))
                  (Tree.split
                    (Tree.witness (-19 / 64) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-45 / 64) true)
                          (Tree.witness (-19 / 64) true))
                        (Tree.witness (-55 / 192) true))
                      (Tree.witness (-67 / 96) true)))))
              (Tree.split
                (Tree.witness (7 / 64) false)
                (Tree.split
                  (Tree.witness (-7 / 24) true)
                  (Tree.witness (7 / 64) false))))
            (Tree.witness (-24 / 17) false)))
        (Tree.split
          (Tree.witness (11 / 96) false)
          (Tree.split
            (Tree.witness (7 / 64) false)
            (Tree.witness (-17 / 24) true))))
      (Tree.split
        (Tree.witness (-7 / 24) true)
        (Tree.split
          (Tree.witness (-5 / 16) true)
          (Tree.split
            (Tree.witness (-19 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-59 / 192) true)
                    (Tree.witness (-133 / 192) true))
                  (Tree.witness (-67 / 96) true))
                (Tree.witness (-59 / 192) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-7 / 24) true)
                  (Tree.witness (7 / 64) false))
                (Tree.witness (-5 / 16) true)))))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-55 / 192) true)
          (Tree.split
            (Tree.witness (11 / 96) false)
            (Tree.witness (-192 / 137) false)))
        (Tree.witness (5 / 48) false))
      (Tree.witness (-19 / 64) true)))

private theorem cover7LLRLRRRRLRRRLLLRLRLLLLRLLLRL : Exterior false false false (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (11 / 16), (23 / 32), (-1), (-15 / 16), (1 / 2), (9 / 16)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (11 / 16), (23 / 32), (-1), (-15 / 16), (1 / 2), (9 / 16)⟩ : Box) 3 cover7LLRLRRRRLRRRLLLRLRLLLLRLLLRLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRLLLRLRLLLLRLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-24 / 17) false)
      (Tree.split
        (Tree.witness (-24 / 17) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-59 / 192) true)
            (Tree.witness (-24 / 17) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-45 / 64) true)
                (Tree.witness (-19 / 64) true))
              (Tree.split
                (Tree.witness (-67 / 96) true)
                (Tree.witness (-29 / 96) true)))
            (Tree.witness (-24 / 17) false)))))
    (Tree.split
      (Tree.witness (-192 / 137) false)
      (Tree.split
        (Tree.witness (-24 / 17) false)
        (Tree.split
          (Tree.witness (-29 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 45) false)
                (Tree.witness (-59 / 192) true))
              (Tree.split
                (Tree.witness (7 / 64) false)
                (Tree.witness (-59 / 192) true)))
            (Tree.witness (-24 / 17) false))))))

private theorem cover7LLRLRRRRLRRRLLLRLRLLLLRLLLRR : Exterior false false false (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (23 / 32), (3 / 4), (-1), (-15 / 16), (1 / 2), (9 / 16)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (23 / 32), (3 / 4), (-1), (-15 / 16), (1 / 2), (9 / 16)⟩ : Box) 3 cover7LLRLRRRRLRRRLLLRLRLLLLRLLLRRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRLLLRLRLLLLRLLLR : Exterior false false false (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (11 / 16), (3 / 4), (-1), (-15 / 16), (1 / 2), (9 / 16)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (11 / 16), (3 / 4), (-1), (-15 / 16), (1 / 2), (9 / 16)⟩ : Box) 2 = (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (11 / 16), (23 / 32), (-1), (-15 / 16), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (11 / 16), (3 / 4), (-1), (-15 / 16), (1 / 2), (9 / 16)⟩ : Box) 2 = (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (23 / 32), (3 / 4), (-1), (-15 / 16), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (11 / 16), (3 / 4), (-1), (-15 / 16), (1 / 2), (9 / 16)⟩ : Box) 2 (hl.symm ▸ cover7LLRLRRRRLRRRLLLRLRLLLLRLLLRL) (hr.symm ▸ cover7LLRLRRRRLRRRLLLRLRLLLLRLLLRR)


private theorem cover7LLRLRRRRLRRRLLLRLRLLLLRLLL : Exterior false false false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (-1), (-15 / 16), (1 / 2), (9 / 16)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (-1), (-15 / 16), (1 / 2), (9 / 16)⟩ : Box) 1 = (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (11 / 16), (3 / 4), (-1), (-15 / 16), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (-1), (-15 / 16), (1 / 2), (9 / 16)⟩ : Box) 1 = (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (11 / 16), (3 / 4), (-1), (-15 / 16), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (-1), (-15 / 16), (1 / 2), (9 / 16)⟩ : Box) 1 (hl.symm ▸ cover7LLRLRRRRLRRRLLLRLRLLLLRLLLL) (hr.symm ▸ cover7LLRLRRRRLRRRLLLRLRLLLLRLLLR)

private def cover7LLRLRRRRLRRRLLLRLRLLLLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (7 / 64) false)
      (Tree.split
        (Tree.split
          (Tree.witness (5 / 48) false)
          (Tree.witness (-59 / 192) true))
        (Tree.witness (5 / 48) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (19 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-59 / 192) true)
              (Tree.split
                (Tree.witness (11 / 96) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-137 / 192) true)
                    (Tree.witness (-29 / 96) true))
                  (Tree.witness (7 / 64) false))))
            (Tree.witness (19 / 192) false)))
        (Tree.witness (19 / 192) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-139 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-19 / 64) true)
                (Tree.witness (-133 / 192) true))
              (Tree.witness (-45 / 64) true))
            (Tree.witness (-17 / 24) true)))
        (Tree.split
          (Tree.witness (-139 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (7 / 64) false)
              (Tree.split
                (Tree.witness (5 / 48) false)
                (Tree.witness (-23 / 32) true)))
            (Tree.witness (-67 / 96) true))))))

private theorem cover7LLRLRRRRLRRRLLLRLRLLLLRLLR : Exterior false false false (⟨(-3 / 32), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (-1), (-15 / 16), (1 / 2), (9 / 16)⟩ : Box) :=
  check_sound false false false (⟨(-3 / 32), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (-1), (-15 / 16), (1 / 2), (9 / 16)⟩ : Box) 1 cover7LLRLRRRRLRRRLLLRLRLLLLRLLRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRLLLRLRLLLLRLL : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (-1), (-15 / 16), (1 / 2), (9 / 16)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (-1), (-15 / 16), (1 / 2), (9 / 16)⟩ : Box) 0 = (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (-1), (-15 / 16), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (-1), (-15 / 16), (1 / 2), (9 / 16)⟩ : Box) 0 = (⟨(-3 / 32), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (-1), (-15 / 16), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (-1), (-15 / 16), (1 / 2), (9 / 16)⟩ : Box) 0 (hl.symm ▸ cover7LLRLRRRRLRRRLLLRLRLLLLRLLL) (hr.symm ▸ cover7LLRLRRRRLRRRLLLRLRLLLLRLLR)

private def cover7LLRLRRRRLRRRLLLRLRLLLLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-5 / 16) true)
    (Tree.split
      (Tree.witness (-1 / 3) true)
      (Tree.split
        (Tree.witness (-61 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-59 / 192) true)
              (Tree.split
                (Tree.witness (-31 / 96) true)
                (Tree.split
                  (Tree.witness (-5 / 16) true)
                  (Tree.witness (-45 / 64) true))))
            (Tree.witness (-65 / 192) true))
          (Tree.witness (-29 / 96) true)))))

private theorem cover7LLRLRRRRLRRRLLLRLRLLLLRLR : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (-1), (-15 / 16), (9 / 16), (5 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (-1), (-15 / 16), (9 / 16), (5 / 8)⟩ : Box) 0 cover7LLRLRRRRLRRRLLLRLRLLLLRLRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRLLLRLRLLLLRL : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (-1), (-15 / 16), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (-1), (-15 / 16), (1 / 2), (5 / 8)⟩ : Box) 4 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (-1), (-15 / 16), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (-1), (-15 / 16), (1 / 2), (5 / 8)⟩ : Box) 4 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (-1), (-15 / 16), (9 / 16), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (-1), (-15 / 16), (1 / 2), (5 / 8)⟩ : Box) 4 (hl.symm ▸ cover7LLRLRRRRLRRRLLLRLRLLLLRLL) (hr.symm ▸ cover7LLRLRRRRLRRRLLLRLRLLLLRLR)

private def cover7LLRLRRRRLRRRLLLRLRLLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-19 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (5 / 48) false)
              (Tree.witness (-29 / 96) true))
            (Tree.witness (5 / 48) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 137) false)
              (Tree.split
                (Tree.witness (-55 / 192) true)
                (Tree.split
                  (Tree.witness (-59 / 192) true)
                  (Tree.split
                    (Tree.witness (-19 / 64) true)
                    (Tree.witness (-24 / 17) false)))))
            (Tree.witness (-192 / 133) false))))
      (Tree.witness (19 / 192) false))
    (Tree.witness (-5 / 16) true))

private theorem cover7LLRLRRRRLRRRLLLRLRLLLLRR : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (-15 / 16), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (-15 / 16), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 4 cover7LLRLRRRRLRRRLLLRLRLLLLRRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRLLLRLRLLLLR : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 3 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (-1), (-15 / 16), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 3 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (-15 / 16), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 3 (hl.symm ▸ cover7LLRLRRRRLRRRLLLRLRLLLLRL) (hr.symm ▸ cover7LLRLRRRRLRRRLLLRLRLLLLRR)


private theorem cover7LLRLRRRRLRRRLLLRLRLLLL : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (3 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (3 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 2 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (3 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 2 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (3 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 2 (hl.symm ▸ cover7LLRLRRRRLRRRLLLRLRLLLLL) (hr.symm ▸ cover7LLRLRRRRLRRRLLLRLRLLLLR)

public theorem cover7LLRLRRRRLRRRLLLRLRLLLL_checked : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (3 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) := cover7LLRLRRRRLRRRLLLRLRLLLL

end CFM.Six.PhaseCover
