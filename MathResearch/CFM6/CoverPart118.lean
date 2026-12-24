module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover5LLLRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-5 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (59 / 192) false)
                (Tree.witness (-1 / 24) true))
              (Tree.witness (-7 / 96) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (192) true)
              (Tree.witness (-1 / 24) true))
            (Tree.split
              (Tree.witness (64) true)
              (Tree.witness (-3 / 64) true))))
        (Tree.split
          (Tree.witness (11 / 32) false)
          (Tree.split
            (Tree.split
              (Tree.witness (64) true)
              (Tree.witness (-1 / 32) true))
            (Tree.split
              (Tree.witness (192 / 5) true)
              (Tree.witness (13 / 48) false)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (12 / 5) false)
            (Tree.split
              (Tree.witness (192 / 73) false)
              (Tree.witness (-5 / 48) true)))
          (Tree.witness (12 / 5) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 25) false)
              (Tree.witness (-19 / 192) true))
            (Tree.split
              (Tree.witness (96 / 41) false)
              (Tree.witness (-11 / 96) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 17) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 79) false)
                  (Tree.split
                    (Tree.witness (-1 / 12) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (96 / 5) true)
                        (Tree.witness (-1 / 12) true))
                      (Tree.witness (192 / 85) false))))
                (Tree.witness (192 / 77) false)))
            (Tree.split
              (Tree.witness (192 / 13) true)
              (Tree.split
                (Tree.witness (-7 / 96) true)
                (Tree.witness (64 / 27) false)))))))
    (Tree.witness (-7 / 96) true))

private theorem cover5LLLRLLLL : Exterior false true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 cover5LLLRLLLLTree (by decide +kernel)

private def cover5LLLRLLLRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (7 / 24) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-13 / 192) true)
              (Tree.split
                (Tree.witness (64 / 3) true)
                (Tree.witness (-17 / 192) true)))
            (Tree.witness (96 / 43) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-7 / 96) true)
              (Tree.split
                (Tree.witness (64 / 3) true)
                (Tree.witness (-3 / 32) true)))
            (Tree.split
              (Tree.witness (24) true)
              (Tree.split
                (Tree.witness (32) true)
                (Tree.witness (-13 / 192) true))))))
      (Tree.witness (-13 / 192) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (19 / 64) false)
              (Tree.witness (-1) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (7 / 24) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (7 / 24) false)
                        (Tree.witness (-192 / 107) true))
                      (Tree.witness (32 / 15) false))
                    (Tree.witness (19 / 64) false)))
                (Tree.witness (25 / 96) false))
              (Tree.witness (-192 / 191) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (13 / 48) false)
              (Tree.witness (-192 / 191) false))
            (Tree.split
              (Tree.witness (9 / 32) false)
              (Tree.split
                (Tree.witness (-1) false)
                (Tree.witness (25 / 96) false)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-32 / 17) true)
                (Tree.witness (-5 / 96) true))
              (Tree.witness (-24 / 13) true))
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 29) false)
                (Tree.split
                  (Tree.witness (13 / 48) false)
                  (Tree.witness (24 / 11) false)))
              (Tree.witness (-192 / 101) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (7 / 24) false)
                  (Tree.split
                    (Tree.witness (-48 / 25) true)
                    (Tree.split
                      (Tree.witness (-48 / 25) true)
                      (Tree.witness (16) true))))
                (Tree.witness (-13 / 192) true))
              (Tree.witness (-192 / 101) true))
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 11) true)
                (Tree.witness (17 / 64) false))
              (Tree.split
                (Tree.witness (-48 / 25) true)
                (Tree.split
                  (Tree.witness (17 / 64) false)
                  (Tree.split
                    (Tree.witness (-64 / 33) true)
                    (Tree.witness (53 / 192) false))))))))
      (Tree.witness (49 / 192) false)))

private theorem cover5LLLRLLLRLLLL : Exterior false true false (⟨(-1), (-3 / 4), (-1), (-3 / 4), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1), (-3 / 4), (-1), (-3 / 4), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 2 cover5LLLRLLLRLLLLTree (by decide +kernel)

private def cover5LLLRLLLRLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (59 / 192) false)
            (Tree.split
              (Tree.witness (96) true)
              (Tree.witness (13 / 48) false)))
          (Tree.witness (64) true))
        (Tree.split
          (Tree.witness (55 / 192) false)
          (Tree.witness (48) true)))
      (Tree.witness (24) true))
    (Tree.witness (9 / 32) false))

private theorem cover5LLLRLLLRLLLRL : Exterior false true false (⟨(-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 3 cover5LLLRLLLRLLLRLTree (by decide +kernel)

private def cover5LLLRLLLRLLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 33) false)
              (Tree.witness (29 / 96) false))
            (Tree.witness (192 / 7) true))
          (Tree.witness (13 / 48) false))
        (Tree.split
          (Tree.witness (-1) false)
          (Tree.split
            (Tree.witness (9 / 32) false)
            (Tree.split
              (Tree.split
                (Tree.witness (55 / 192) false)
                (Tree.split
                  (Tree.witness (9 / 32) false)
                  (Tree.witness (-1) false)))
              (Tree.witness (9 / 32) false)))))
      (Tree.split
        (Tree.witness (48 / 25) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1) false)
                (Tree.witness (24) true))
              (Tree.split
                (Tree.witness (-1) false)
                (Tree.witness (192 / 7) true)))
            (Tree.witness (64 / 3) true))
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 53) false)
              (Tree.split
                (Tree.witness (9 / 32) false)
                (Tree.witness (96 / 53) false)))
            (Tree.split
              (Tree.witness (32 / 17) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (53 / 192) false)
                  (Tree.witness (-1) false))
                (Tree.witness (32 / 17) false)))))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 3) true)
          (Tree.witness (49 / 192) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-1) false)
            (Tree.split
              (Tree.witness (-1) false)
              (Tree.split
                (Tree.witness (-1) false)
                (Tree.split
                  (Tree.witness (24) true)
                  (Tree.witness (-1) false)))))
          (Tree.witness (17 / 64) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (64) true)
          (Tree.witness (17 / 64) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (32) true)
                  (Tree.witness (-1) false))
                (Tree.witness (192 / 7) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (7 / 24) false)
                  (Tree.witness (-1) false))
                (Tree.witness (24) true)))
            (Tree.witness (64 / 3) true))
          (Tree.split
            (Tree.witness (9 / 32) false)
            (Tree.split
              (Tree.split
                (Tree.witness (53 / 192) false)
                (Tree.split
                  (Tree.witness (53 / 192) false)
                  (Tree.split
                    (Tree.witness (-192 / 191) false)
                    (Tree.witness (25 / 96) false))))
              (Tree.witness (13 / 48) false)))))))

private theorem cover5LLLRLLLRLLLRRLL : Exterior false true false (⟨(-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4)⟩ : Box) 0 cover5LLLRLLLRLLLRRLLTree (by decide +kernel)

private def cover5LLLRLLLRLLLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (48 / 23) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-32 / 17) true)
              (Tree.split
                (Tree.witness (-192 / 191) false)
                (Tree.witness (96 / 5) true)))
            (Tree.witness (-64 / 33) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 25) true)
                (Tree.witness (64 / 33) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (13 / 48) false)
                  (Tree.witness (-1) false))
                (Tree.split
                  (Tree.witness (192 / 95) false)
                  (Tree.witness (-192 / 191) false))))
            (Tree.witness (192 / 97) false))))
      (Tree.witness (64 / 33) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 7) true)
          (Tree.split
            (Tree.witness (25 / 96) false)
            (Tree.witness (192 / 13) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 63) false)
                (Tree.witness (96 / 5) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 3) true)
                  (Tree.witness (-1) false))
                (Tree.witness (96 / 5) true)))
            (Tree.witness (192 / 11) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (13 / 48) false)
                (Tree.split
                  (Tree.witness (17 / 64) false)
                  (Tree.witness (-96 / 95) false)))
              (Tree.witness (25 / 96) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 31) false)
                  (Tree.witness (-32 / 31) false))
                (Tree.witness (64 / 33) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (17 / 64) false)
                  (Tree.witness (-24 / 23) false))
                (Tree.split
                  (Tree.witness (9 / 32) false)
                  (Tree.split
                    (Tree.witness (-24 / 23) false)
                    (Tree.witness (49 / 192) false))))))))
      (Tree.split
        (Tree.witness (24) true)
        (Tree.split
          (Tree.witness (24) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (9 / 32) false)
                  (Tree.witness (-32 / 31) false))
                (Tree.witness (192 / 13) true))
              (Tree.split
                (Tree.witness (53 / 192) false)
                (Tree.witness (16) true)))
            (Tree.witness (96 / 7) true))))))

private theorem cover5LLLRLLLRLLLRRLR : Exterior false true false (⟨(-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (0), (1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (0), (1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) 0 cover5LLLRLLLRLLLRRLRTree (by decide +kernel)


private theorem cover5LLLRLLLRLLLRRL : Exterior false true false (⟨(-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (0), (1 / 4), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (0), (1 / 4), (-1), (-1 / 2)⟩ : Box) 4 = (⟨(-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (0), (1 / 4), (-1), (-1 / 2)⟩ : Box) 4 = (⟨(-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (0), (1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (0), (1 / 4), (-1), (-1 / 2)⟩ : Box) 4 (hl.symm ▸ cover5LLLRLLLRLLLRRLL) (hr.symm ▸ cover5LLLRLLLRLLLRRLR)

private def cover5LLLRLLLRLLLRRRTree : Tree :=
  (Tree.split
    (Tree.witness (25 / 96) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (49 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (49 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (17 / 64) false)
                  (Tree.witness (96 / 49) false))
                (Tree.witness (49 / 192) false)))
            (Tree.witness (11 / 48) false)))
        (Tree.witness (32 / 19) false))
      (Tree.witness (17 / 64) false)))

private theorem cover5LLLRLLLRLLLRRR : Exterior false true false (⟨(-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 2), (-1), (-1 / 2)⟩ : Box) 4 cover5LLLRLLLRLLLRRRTree (by decide +kernel)


private theorem cover5LLLRLLLRLLLRR : Exterior false true false (⟨(-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 3 = (⟨(-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (0), (1 / 4), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 3 = (⟨(-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 3 (hl.symm ▸ cover5LLLRLLLRLLLRRL) (hr.symm ▸ cover5LLLRLLLRLLLRRR)


private theorem cover5LLLRLLLRLLLR : Exterior false true false (⟨(-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 2 = (⟨(-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 2 = (⟨(-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 2 (hl.symm ▸ cover5LLLRLLLRLLLRL) (hr.symm ▸ cover5LLLRLLLRLLLRR)


private theorem cover5LLLRLLLRLLL : Exterior false true false (⟨(-1), (-3 / 4), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1), (-3 / 4), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(-1), (-3 / 4), (-1), (-3 / 4), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-3 / 4), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (-3 / 4), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 1 (hl.symm ▸ cover5LLLRLLLRLLLL) (hr.symm ▸ cover5LLLRLLLRLLLR)

private def cover5LLLRLLLRLLRLTree : Tree :=
  (Tree.split
    (Tree.witness (55 / 192) false)
    (Tree.split
      (Tree.split
        (Tree.witness (13 / 48) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (9 / 32) false)
              (Tree.split
                (Tree.witness (-192 / 101) true)
                (Tree.witness (1 / 4) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (16) true)
                (Tree.witness (47 / 192) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-32 / 17) true)
                      (Tree.split
                        (Tree.witness (13 / 48) false)
                        (Tree.witness (-1) false)))
                    (Tree.witness (17 / 64) false))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 101) true)
                      (Tree.witness (64 / 5) true))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (13 / 48) false)
                        (Tree.witness (-64 / 63) false))
                      (Tree.witness (64 / 5) true))))
                (Tree.witness (1 / 4) false))))
          (Tree.witness (17 / 64) false)))
      (Tree.witness (15 / 64) false)))

private theorem cover5LLLRLLLRLLRL : Exterior false true false (⟨(-3 / 4), (-1 / 2), (-1), (-3 / 4), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 4), (-1 / 2), (-1), (-3 / 4), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 2 cover5LLLRLLLRLLRLTree (by decide +kernel)

private def cover5LLLRLLLRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (9 / 32) false)
        (Tree.witness (192 / 11) true))
      (Tree.witness (1 / 4) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (17 / 64) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (53 / 192) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1) false)
                      (Tree.split
                        (Tree.witness (13 / 48) false)
                        (Tree.witness (-1) false)))
                    (Tree.witness (17 / 64) false)))
                (Tree.witness (1 / 4) false)))
            (Tree.split
              (Tree.witness (7 / 24) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (7 / 24) false)
                      (Tree.witness (24) true))
                    (Tree.witness (9 / 32) false))
                  (Tree.witness (96 / 5) true))
                (Tree.witness (49 / 192) false))))
          (Tree.witness (13 / 48) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 7) true)
                (Tree.witness (1 / 4) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (9 / 32) false)
                        (Tree.witness (-1) false))
                      (Tree.witness (96 / 5) true))
                    (Tree.split
                      (Tree.witness (53 / 192) false)
                      (Tree.witness (192 / 11) true)))
                  (Tree.witness (16) true))
                (Tree.witness (17 / 64) false)))
            (Tree.split
              (Tree.witness (64 / 3) true)
              (Tree.split
                (Tree.witness (64 / 3) true)
                (Tree.split
                  (Tree.witness (17 / 64) false)
                  (Tree.witness (96 / 7) true)))))
          (Tree.split
            (Tree.split
              (Tree.witness (49 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (49 / 192) false)
                  (Tree.witness (96 / 7) true))
                (Tree.witness (15 / 64) false)))
            (Tree.split
              (Tree.witness (192 / 11) true)
              (Tree.split
                (Tree.witness (96 / 5) true)
                (Tree.witness (47 / 192) false))))))
      (Tree.witness (23 / 96) false)))

private theorem cover5LLLRLLLRLLRR : Exterior false true false (⟨(-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 2 cover5LLLRLLLRLLRRTree (by decide +kernel)


private theorem cover5LLLRLLLRLLR : Exterior false true false (⟨(-3 / 4), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-3 / 4), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(-3 / 4), (-1 / 2), (-1), (-3 / 4), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 4), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 4), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 1 (hl.symm ▸ cover5LLLRLLLRLLRL) (hr.symm ▸ cover5LLLRLLLRLLRR)


private theorem cover5LLLRLLLRLL : Exterior false true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(-1), (-3 / 4), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(-3 / 4), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 0 (hl.symm ▸ cover5LLLRLLLRLLL) (hr.symm ▸ cover5LLLRLLLRLLR)

private def cover5LLLRLLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (96 / 41) false)
        (Tree.witness (-23 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 95) true)
              (Tree.witness (32 / 15) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 13) true)
                  (Tree.witness (-23 / 192) true))
                (Tree.witness (-96 / 49) true))
              (Tree.split
                (Tree.witness (96 / 43) false)
                (Tree.witness (-96 / 47) true))))
          (Tree.witness (192 / 85) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-23 / 192) true)
              (Tree.split
                (Tree.witness (-11 / 96) true)
                (Tree.witness (-32 / 15) true)))
            (Tree.witness (-19 / 192) true))
          (Tree.witness (-7 / 48) true))))
    (Tree.split
      (Tree.witness (192 / 91) false)
      (Tree.split
        (Tree.witness (64 / 31) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1 / 12) true)
                (Tree.split
                  (Tree.witness (96 / 47) false)
                  (Tree.witness (-19 / 192) true)))
              (Tree.witness (192 / 97) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-3 / 32) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-19 / 192) true)
                          (Tree.witness (-192 / 95) true))
                        (Tree.witness (192 / 95) false))
                      (Tree.witness (1 / 4) false))
                    (Tree.witness (192 / 91) false))
                  (Tree.witness (-7 / 64) true)))
              (Tree.split
                (Tree.witness (96 / 47) false)
                (Tree.split
                  (Tree.witness (2) false)
                  (Tree.split
                    (Tree.witness (11 / 48) false)
                    (Tree.witness (96 / 47) false))))))
          (Tree.witness (32 / 15) false)))))

private theorem cover5LLLRLLLRLRL : Exterior false true false (⟨(-1), (-3 / 4), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1), (-3 / 4), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 cover5LLLRLLLRLRLTree (by decide +kernel)

private def cover5LLLRLLLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-7 / 64) true)
            (Tree.witness (192 / 13) true))
          (Tree.split
            (Tree.witness (-7 / 64) true)
            (Tree.witness (96 / 7) true)))
        (Tree.witness (-25 / 192) true))
      (Tree.witness (-1 / 8) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 7) true)
                (Tree.witness (-1 / 8) true))
              (Tree.witness (-96 / 47) true))
            (Tree.split
              (Tree.witness (32 / 3) true)
              (Tree.split
                (Tree.witness (64 / 5) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-2) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (192 / 13) true)
                          (Tree.witness (-5 / 48) true))
                        (Tree.witness (-192 / 97) true)))
                    (Tree.witness (17 / 64) false))
                  (Tree.split
                    (Tree.witness (-192 / 91) true)
                    (Tree.split
                      (Tree.witness (-1 / 8) true)
                      (Tree.witness (192 / 19) true)))))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 5) true)
                (Tree.witness (-25 / 192) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 97) true)
                    (Tree.split
                      (Tree.witness (-96 / 49) true)
                      (Tree.split
                        (Tree.witness (49 / 192) false)
                        (Tree.witness (-64 / 33) true))))
                  (Tree.witness (48 / 5) true))
                (Tree.split
                  (Tree.witness (23 / 96) false)
                  (Tree.witness (-7 / 48) true))))
            (Tree.split
              (Tree.split
                (Tree.witness (16) true)
                (Tree.witness (13 / 48) false))
              (Tree.split
                (Tree.witness (192 / 17) true)
                (Tree.split
                  (Tree.witness (23 / 96) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-25 / 192) true)
                      (Tree.witness (48 / 5) true))
                    (Tree.witness (25 / 96) false)))))))
        (Tree.split
          (Tree.witness (192 / 91) false)
          (Tree.witness (-5 / 32) true)))
      (Tree.witness (-5 / 48) true)))

private theorem cover5LLLRLLLRLRRL : Exterior false true false (⟨(-3 / 4), (-1 / 2), (-1), (-3 / 4), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 4), (-1 / 2), (-1), (-3 / 4), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 cover5LLLRLLLRLRRLTree (by decide +kernel)

private def cover5LLLRLLLRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (64 / 5) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-7 / 64) true)
            (Tree.witness (192 / 95) false))
          (Tree.witness (25 / 96) false))
        (Tree.witness (-11 / 96) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 13) true)
              (Tree.split
                (Tree.witness (16) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (96 / 7) true)
                        (Tree.witness (-96 / 47) true))
                      (Tree.witness (64 / 5) true))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (49 / 192) false)
                        (Tree.split
                          (Tree.witness (96 / 7) true)
                          (Tree.witness (15 / 64) false)))
                      (Tree.witness (64 / 5) true)))
                  (Tree.witness (12) true))))
            (Tree.witness (192 / 13) true))
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 7) true)
              (Tree.split
                (Tree.witness (192 / 13) true)
                (Tree.split
                  (Tree.witness (47 / 192) false)
                  (Tree.witness (192 / 17) true))))
            (Tree.witness (96 / 7) true)))
        (Tree.witness (192 / 19) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-5 / 48) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (15 / 64) false)
                  (Tree.split
                    (Tree.witness (2) false)
                    (Tree.witness (49 / 192) false)))
                (Tree.witness (-11 / 96) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 7) true)
                (Tree.witness (-5 / 48) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (49 / 192) false)
                  (Tree.witness (32 / 3) true))
                (Tree.witness (43 / 192) false))))
          (Tree.witness (47 / 192) false))
        (Tree.split
          (Tree.witness (96 / 49) false)
          (Tree.split
            (Tree.witness (-29 / 192) true)
            (Tree.split
              (Tree.witness (64 / 7) true)
              (Tree.split
                (Tree.witness (48 / 5) true)
                (Tree.witness (-9 / 64) true))))))))

private theorem cover5LLLRLLLRLRRR : Exterior false true false (⟨(-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 cover5LLLRLLLRLRRRTree (by decide +kernel)


private theorem cover5LLLRLLLRLRR : Exterior false true false (⟨(-3 / 4), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-3 / 4), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 = (⟨(-3 / 4), (-1 / 2), (-1), (-3 / 4), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 4), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 = (⟨(-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 4), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 (hl.symm ▸ cover5LLLRLLLRLRRL) (hr.symm ▸ cover5LLLRLLLRLRRR)


private theorem cover5LLLRLLLRLR : Exterior false true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 = (⟨(-1), (-3 / 4), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 = (⟨(-3 / 4), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 (hl.symm ▸ cover5LLLRLLLRLRL) (hr.symm ▸ cover5LLLRLLLRLRR)


private theorem cover5LLLRLLLRL : Exterior false true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover5LLLRLLLRLL) (hr.symm ▸ cover5LLLRLLLRLR)

private def cover5LLLRLLLRRTree : Tree :=
  (Tree.split
    (Tree.witness (23 / 96) false)
    (Tree.witness (-5 / 48) true))

private theorem cover5LLLRLLLRR : Exterior false true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) 4 cover5LLLRLLLRRTree (by decide +kernel)


private theorem cover5LLLRLLLR : Exterior false true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover5LLLRLLLRL) (hr.symm ▸ cover5LLLRLLLRR)


private theorem cover5LLLRLLL : Exterior false true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover5LLLRLLLL) (hr.symm ▸ cover5LLLRLLLR)

private def cover5LLLRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (48) true)
        (Tree.split
          (Tree.split
            (Tree.witness (48) true)
            (Tree.split
              (Tree.witness (192) true)
              (Tree.split
                (Tree.witness (55 / 192) false)
                (Tree.witness (32) true))))
          (Tree.witness (192) true)))
      (Tree.split
        (Tree.witness (192 / 83) false)
        (Tree.split
          (Tree.witness (64 / 29) false)
          (Tree.witness (96 / 5) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-3 / 64) true)
          (Tree.witness (64) true))
        (Tree.split
          (Tree.witness (-7 / 192) true)
          (Tree.split
            (Tree.witness (48) true)
            (Tree.split
              (Tree.witness (48) true)
              (Tree.witness (-3 / 64) true)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 83) false)
              (Tree.witness (-3 / 32) true))
            (Tree.split
              (Tree.witness (24 / 11) false)
              (Tree.witness (-5 / 48) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 31) false)
              (Tree.split
                (Tree.witness (-13 / 192) true)
                (Tree.witness (96 / 43) false)))
            (Tree.split
              (Tree.witness (192 / 13) true)
              (Tree.split
                (Tree.witness (-5 / 64) true)
                (Tree.witness (64 / 29) false)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-13 / 192) true)
                  (Tree.split
                    (Tree.witness (-1 / 12) true)
                    (Tree.witness (-67 / 96) true)))
                (Tree.witness (192 / 83) false))
              (Tree.witness (-19 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-5 / 64) true)
                (Tree.witness (96 / 43) false))
              (Tree.witness (-7 / 64) true)))
          (Tree.split
            (Tree.witness (-17 / 24) true)
            (Tree.split
              (Tree.witness (96 / 7) true)
              (Tree.split
                (Tree.witness (-5 / 64) true)
                (Tree.split
                  (Tree.witness (192 / 91) false)
                  (Tree.split
                    (Tree.witness (-7 / 64) true)
                    (Tree.witness (-73 / 96) true))))))))))

private theorem cover5LLLRLLRL : Exterior false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 cover5LLLRLLRLTree (by decide +kernel)

private def cover5LLLRLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 25) false)
              (Tree.witness (55 / 192) false))
            (Tree.witness (64 / 33) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 17) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 5) true)
                  (Tree.split
                    (Tree.witness (192 / 5) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (96 / 53) false)
                        (Tree.split
                          (Tree.witness (9 / 32) false)
                          (Tree.witness (96 / 5) true)))
                      (Tree.witness (192 / 11) true))))
                (Tree.witness (192 / 7) true)))
            (Tree.witness (64 / 3) true))
          (Tree.witness (192 / 115) false)))
      (Tree.witness (96 / 53) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (48) true)
          (Tree.split
            (Tree.witness (17 / 64) false)
            (Tree.split
              (Tree.witness (16) true)
              (Tree.witness (17 / 64) false))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (32) true)
                  (Tree.split
                    (Tree.witness (32) true)
                    (Tree.split
                      (Tree.witness (9 / 32) false)
                      (Tree.witness (16) true))))
                (Tree.witness (24) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (9 / 32) false)
                  (Tree.split
                    (Tree.witness (-17 / 32) true)
                    (Tree.witness (49 / 192) false)))
                (Tree.witness (96 / 5) true)))
            (Tree.witness (16) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 4) false)
                (Tree.witness (32 / 19) false))
              (Tree.witness (1 / 4) false))
            (Tree.split
              (Tree.split
                (Tree.witness (17 / 64) false)
                (Tree.witness (192 / 113) false))
              (Tree.split
                (Tree.witness (11 / 48) false)
                (Tree.split
                  (Tree.witness (47 / 192) false)
                  (Tree.split
                    (Tree.witness (192 / 13) true)
                    (Tree.witness (43 / 192) false))))))))
      (Tree.split
        (Tree.witness (192 / 5) true)
        (Tree.split
          (Tree.witness (32) true)
          (Tree.split
            (Tree.witness (48 / 29) false)
            (Tree.witness (192 / 13) true))))))

private theorem cover5LLLRLLRRLL : Exterior false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 0 cover5LLLRLLRRLLTree (by decide +kernel)

private def cover5LLLRLLRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (96 / 49) false)
    (Tree.split
      (Tree.split
        (Tree.witness (12) true)
        (Tree.split
          (Tree.witness (96 / 7) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 7) true)
                  (Tree.split
                    (Tree.witness (96 / 7) true)
                    (Tree.split
                      (Tree.witness (43 / 192) false)
                      (Tree.witness (192 / 19) true))))
                (Tree.witness (96 / 7) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (12) true)
                  (Tree.split
                    (Tree.witness (64 / 5) true)
                    (Tree.witness (41 / 192) false)))
                (Tree.witness (64 / 5) true)))
            (Tree.witness (48 / 5) true))))
      (Tree.witness (64 / 5) true)))

private theorem cover5LLLRLLRRLR : Exterior false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 cover5LLLRLLRRLRTree (by decide +kernel)


private theorem cover5LLLRLLRRL : Exterior false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover5LLLRLLRRLL) (hr.symm ▸ cover5LLLRLLRRLR)

private def cover5LLLRLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (17 / 64) false)
          (Tree.split
            (Tree.witness (64 / 41) false)
            (Tree.witness (43 / 192) false)))
        (Tree.witness (96 / 61) false))
      (Tree.split
        (Tree.witness (23 / 96) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (13 / 48) false)
              (Tree.witness (192 / 11) true))
            (Tree.witness (47 / 192) false))
          (Tree.split
            (Tree.witness (96 / 61) false)
            (Tree.witness (15 / 64) false)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 33) false)
            (Tree.witness (-11 / 96) true))
          (Tree.split
            (Tree.witness (48 / 29) false)
            (Tree.split
              (Tree.witness (-1 / 12) true)
              (Tree.witness (-25 / 192) true))))
        (Tree.witness (64 / 37) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1 / 12) true)
                (Tree.witness (23 / 96) false))
              (Tree.witness (-7 / 64) true))
            (Tree.witness (-23 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (7 / 32) false)
                  (Tree.witness (48 / 29) false))
                (Tree.witness (41 / 192) false))
              (Tree.split
                (Tree.witness (192 / 101) false)
                (Tree.split
                  (Tree.witness (-25 / 192) true)
                  (Tree.witness (8) true))))
            (Tree.witness (-19 / 192) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 5) true)
            (Tree.split
              (Tree.witness (-7 / 96) true)
              (Tree.witness (192 / 19) true)))
          (Tree.split
            (Tree.witness (96 / 59) false)
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 39) false)
                (Tree.witness (43 / 192) false))
              (Tree.witness (192 / 113) false)))))))

private theorem cover5LLLRLLRRR : Exterior false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) 4 cover5LLLRLLRRRTree (by decide +kernel)


private theorem cover5LLLRLLRR : Exterior false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover5LLLRLLRRL) (hr.symm ▸ cover5LLLRLLRRR)


private theorem cover5LLLRLLR : Exterior false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover5LLLRLLRL) (hr.symm ▸ cover5LLLRLLRR)


private theorem cover5LLLRLL : Exterior false true false (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover5LLLRLLL) (hr.symm ▸ cover5LLLRLLR)

public theorem cover5LLLRLL_checked : Exterior false true false (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := cover5LLLRLL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (-17 / 64) true)
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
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
                    (Tree.split
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.witness (25000000 / 5300587) true)))
                      (Tree.witness (25000000 / 5300587) true)))))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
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
                      (Tree.witness (-1638027 / 6250000) true))))))
            (Tree.witness (-1638027 / 6250000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRRTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRR_checked : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRLLLLLTree : Tree :=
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
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.witness (-1638027 / 6250000) true))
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
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true)))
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
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (-60607241 / 100000000) true))
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-1638027 / 6250000) true)))))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.split
                  (Tree.witness (-39 / 64) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))))))
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRLLLLL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (67 / 256), (135 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (67 / 256), (135 / 512)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRLLLLRTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))))))
          (Tree.witness (-1638027 / 6250000) true)))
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
                  (Tree.witness (-39 / 64) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (-39 / 64) true))
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRLLLLR : Exterior false true false (⟨(-181 / 1024), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (67 / 256), (135 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-181 / 1024), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (67 / 256), (135 / 512)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRLLLL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (67 / 256), (135 / 512)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (67 / 256), (135 / 512)⟩ : Box) 0 = (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (67 / 256), (135 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (67 / 256), (135 / 512)⟩ : Box) 0 = (⟨(-181 / 1024), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (67 / 256), (135 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (67 / 256), (135 / 512)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRLLLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRLLLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (135 / 512), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (135 / 512), (17 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRLLL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (67 / 256), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (67 / 256), (17 / 64)⟩ : Box) 4 = (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (67 / 256), (135 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (67 / 256), (17 / 64)⟩ : Box) 4 = (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (135 / 512), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (67 / 256), (17 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRLLRLLTree : Tree :=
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
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 149) false)
                      (Tree.witness (-39 / 64) true))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 149) false)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (-60607241 / 100000000) true)))
                    (Tree.witness (-1638027 / 6250000) true)))))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-1638027 / 6250000) true))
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
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 149) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-192 / 149) false)
                    (Tree.witness (-1638027 / 6250000) true)))))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-39 / 64) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))))))
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRLLRLL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRLLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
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
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (15679283 / 100000000) false))))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRLLRLR : Exterior false true false (⟨(-181 / 1024), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-181 / 1024), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRLLRL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) 0 = (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) 0 = (⟨(-181 / 1024), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRLLRRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRLLRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (135 / 512), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (135 / 512), (17 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRLLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 4 = (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 4 = (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (135 / 512), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRLL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 3 = (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 3 = (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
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
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-39 / 64) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-50000000 / 38852541) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-50000000 / 38852541) false)))
            (Tree.witness (-39 / 64) true)))
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-60607241 / 100000000) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRLRLLL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-195 / 512), (265 / 512), (133 / 256), (149 / 256), (299 / 512), (67 / 256), (135 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-195 / 512), (265 / 512), (133 / 256), (149 / 256), (299 / 512), (67 / 256), (135 / 512)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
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
              (Tree.witness (-39 / 64) true))
            (Tree.witness (-60607241 / 100000000) true))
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
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRLRLLR : Exterior false true false (⟨(-181 / 1024), (-45 / 256), (-49 / 128), (-195 / 512), (265 / 512), (133 / 256), (149 / 256), (299 / 512), (67 / 256), (135 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-181 / 1024), (-45 / 256), (-49 / 128), (-195 / 512), (265 / 512), (133 / 256), (149 / 256), (299 / 512), (67 / 256), (135 / 512)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRLRLL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (265 / 512), (133 / 256), (149 / 256), (299 / 512), (67 / 256), (135 / 512)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (265 / 512), (133 / 256), (149 / 256), (299 / 512), (67 / 256), (135 / 512)⟩ : Box) 0 = (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-195 / 512), (265 / 512), (133 / 256), (149 / 256), (299 / 512), (67 / 256), (135 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (265 / 512), (133 / 256), (149 / 256), (299 / 512), (67 / 256), (135 / 512)⟩ : Box) 0 = (⟨(-181 / 1024), (-45 / 256), (-49 / 128), (-195 / 512), (265 / 512), (133 / 256), (149 / 256), (299 / 512), (67 / 256), (135 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (265 / 512), (133 / 256), (149 / 256), (299 / 512), (67 / 256), (135 / 512)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRLRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRLRLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRLRLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (265 / 512), (133 / 256), (149 / 256), (299 / 512), (135 / 512), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (265 / 512), (133 / 256), (149 / 256), (299 / 512), (135 / 512), (17 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRLRL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (265 / 512), (133 / 256), (149 / 256), (299 / 512), (67 / 256), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (265 / 512), (133 / 256), (149 / 256), (299 / 512), (67 / 256), (17 / 64)⟩ : Box) 4 = (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (265 / 512), (133 / 256), (149 / 256), (299 / 512), (67 / 256), (135 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (265 / 512), (133 / 256), (149 / 256), (299 / 512), (67 / 256), (17 / 64)⟩ : Box) 4 = (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (265 / 512), (133 / 256), (149 / 256), (299 / 512), (135 / 512), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (265 / 512), (133 / 256), (149 / 256), (299 / 512), (67 / 256), (17 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.witness (-192 / 149) false))
    (Tree.split
      (Tree.split
        (Tree.split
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
              (Tree.witness (-60607241 / 100000000) true)))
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
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-50000000 / 38852541) false))))
          (Tree.witness (-1638027 / 6250000) true)))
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
        (Tree.witness (-192 / 149) false))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRLRRLL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-195 / 512), (265 / 512), (133 / 256), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-195 / 512), (265 / 512), (133 / 256), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (-39 / 64) true)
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
                (Tree.split
                  (Tree.witness (-39 / 64) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRLRRLR : Exterior false true false (⟨(-181 / 1024), (-45 / 256), (-49 / 128), (-195 / 512), (265 / 512), (133 / 256), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-181 / 1024), (-45 / 256), (-49 / 128), (-195 / 512), (265 / 512), (133 / 256), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRLRRL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (265 / 512), (133 / 256), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (265 / 512), (133 / 256), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) 0 = (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-195 / 512), (265 / 512), (133 / 256), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (265 / 512), (133 / 256), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) 0 = (⟨(-181 / 1024), (-45 / 256), (-49 / 128), (-195 / 512), (265 / 512), (133 / 256), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (265 / 512), (133 / 256), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRLRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRLRRRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRLRRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (265 / 512), (133 / 256), (299 / 512), (75 / 128), (135 / 512), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (265 / 512), (133 / 256), (299 / 512), (75 / 128), (135 / 512), (17 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRLRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (265 / 512), (133 / 256), (299 / 512), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (265 / 512), (133 / 256), (299 / 512), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 4 = (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (265 / 512), (133 / 256), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (265 / 512), (133 / 256), (299 / 512), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 4 = (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (265 / 512), (133 / 256), (299 / 512), (75 / 128), (135 / 512), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (265 / 512), (133 / 256), (299 / 512), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (265 / 512), (133 / 256), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (265 / 512), (133 / 256), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 3 = (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (265 / 512), (133 / 256), (149 / 256), (299 / 512), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (265 / 512), (133 / 256), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 3 = (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (265 / 512), (133 / 256), (299 / 512), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (265 / 512), (133 / 256), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 2 = (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 2 = (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (265 / 512), (133 / 256), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRLR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRL_checked : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRL
private def cover5LLRRRRRRRLRLLLRLRLRRRRRRLLLLTree : Tree :=
  (Tree.split
    (Tree.witness (48 / 11) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (192 / 43) true))
        (Tree.split
          (Tree.witness (-7 / 24) true)
          (Tree.witness (48 / 11) true)))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRRRRRRLLLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRRRRRRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRRRRRRLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 43) true)
            (Tree.witness (-9 / 32) true))
          (Tree.witness (-192 / 145) false))
        (Tree.witness (48 / 11) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 11) true)
                (Tree.split
                  (Tree.witness (-19 / 64) true)
                  (Tree.witness (192 / 43) true)))
              (Tree.witness (-59 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-19 / 64) true)
                  (Tree.witness (48 / 11) true))
                (Tree.split
                  (Tree.witness (-7 / 24) true)
                  (Tree.split
                    (Tree.witness (-55 / 192) true)
                    (Tree.split
                      (Tree.witness (48 / 11) true)
                      (Tree.witness (-192 / 143) false)))))
              (Tree.witness (-59 / 192) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 145) false)
              (Tree.witness (-29 / 96) true))
            (Tree.split
              (Tree.witness (-192 / 145) false)
              (Tree.witness (-29 / 96) true))))
        (Tree.split
          (Tree.witness (192 / 43) true)
          (Tree.split
            (Tree.witness (48 / 11) true)
            (Tree.split
              (Tree.witness (-4 / 3) false)
              (Tree.witness (48 / 11) true))))))
    (Tree.witness (-59 / 192) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRRRRRRLLLRL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (11 / 16), (23 / 32), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (11 / 16), (23 / 32), (3 / 8), (7 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRRRRRRLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRRRRRRLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-9 / 32) true)
          (Tree.witness (-96 / 73) false))
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 43) true)
            (Tree.split
              (Tree.witness (-192 / 145) false)
              (Tree.witness (-55 / 192) true)))
          (Tree.witness (-192 / 145) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 143) false)
                (Tree.split
                  (Tree.witness (-7 / 24) true)
                  (Tree.split
                    (Tree.witness (-55 / 192) true)
                    (Tree.witness (-4 / 3) false))))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-9 / 32) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-55 / 192) true)
                    (Tree.witness (-4 / 3) false))))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-96 / 71) false))
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 15) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 143) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (48 / 11) true)
                      (Tree.split
                        (Tree.witness (-192 / 143) false)
                        (Tree.witness (-55 / 192) true)))
                    (Tree.witness (-4 / 3) false))
                  (Tree.witness (48 / 11) true)))
              (Tree.witness (64 / 15) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 145) false)
              (Tree.split
                (Tree.witness (-4 / 3) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-7 / 24) true)
                    (Tree.witness (-4 / 3) false))
                  (Tree.witness (48 / 11) true))))
            (Tree.witness (-96 / 71) false)))))
    (Tree.witness (-29 / 96) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRRRRRRLLLRR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRRRRRRLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRRRRRRLLLR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) 3 = (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (11 / 16), (23 / 32), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) 3 = (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRRRRRRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRRRRRRLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRRRRRRLLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) 2 = (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) 2 = (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRRRRRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRRRRRRLLLR)

private def cover5LLRRRRRRRLRLLLRLRLRRRRRRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (32 / 7) true)
    (Tree.split
      (Tree.witness (32 / 7) true)
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 43) true)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 43) true)
              (Tree.split
                (Tree.witness (192 / 43) true)
                (Tree.split
                  (Tree.witness (-4 / 3) false)
                  (Tree.witness (48 / 11) true))))
            (Tree.witness (32 / 7) true)))
        (Tree.witness (192 / 43) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLRRRRRRLLR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-9 / 32), (-1 / 4), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-9 / 32), (-1 / 4), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRRRRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRRRRRRLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) 1 = (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) 1 = (⟨(-3 / 16), (-5 / 32), (-9 / 32), (-1 / 4), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRRRRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRRRRRRLLR)

public theorem cover5LLRRRRRRRLRLLLRLRLRRRRRRLL_checked : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLRRRRRRLL
private def cover5LLRRRRRRRLRRLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-71 / 96) true)
        (Tree.witness (32 / 7) true))
      (Tree.split
        (Tree.witness (-145 / 192) true)
        (Tree.split
          (Tree.witness (48 / 11) true)
          (Tree.witness (-47 / 64) true))))
    (Tree.witness (-139 / 192) true))

private theorem cover5LLRRRRRRRLRRLRRRR : Exterior false true false (⟨(-1 / 8), (0), (-1 / 8), (0), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (0), (-1 / 8), (0), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) 2 cover5LLRRRRRRRLRRLRRRRTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRRLRRRR_checked : Exterior false true false (⟨(-1 / 8), (0), (-1 / 8), (0), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) := cover5LLRRRRRRRLRRLRRRR
private def cover5LLRRRRRRRRRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (32 / 7) true)
      (Tree.split
        (Tree.witness (192 / 43) true)
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 15) true)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 43) true)
                (Tree.split
                  (Tree.witness (64 / 15) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (96 / 23) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-1 / 3) true)
                          (Tree.split
                            (Tree.witness (-17 / 48) true)
                            (Tree.split
                              (Tree.split
                                (Tree.split
                                  (Tree.witness (-67 / 192) true)
                                  (Tree.witness (-61 / 96) true))
                                (Tree.witness (-60607241 / 100000000) true))
                              (Tree.witness (-73 / 192) true))))
                        (Tree.witness (48 / 11) true)))
                    (Tree.witness (-3 / 8) true))))
              (Tree.witness (32 / 7) true)))
          (Tree.witness (-23 / 64) true))))
    (Tree.witness (25000000 / 5300587) true))

private theorem cover5LLRRRRRRRRRRLLLL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4)⟩ : Box) 1 cover5LLRRRRRRRRRRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRRRRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192 / 47) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 23) true)
            (Tree.witness (-55 / 96) true))
          (Tree.witness (-33 / 64) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 47) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-77 / 192) true)
                        (Tree.witness (-60607241 / 100000000) true))
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-95 / 192) true))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-35 / 96) true)
                            (Tree.split
                              (Tree.split
                                (Tree.witness (-1 / 3) true)
                                (Tree.witness (-60607241 / 100000000) true))
                              (Tree.witness (-73 / 192) true)))
                          (Tree.split
                            (Tree.witness (-60607241 / 100000000) true)
                            (Tree.split
                              (Tree.witness (-60607241 / 100000000) true)
                              (Tree.witness (-37 / 96) true))))
                        (Tree.witness (64 / 15) true))
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-60607241 / 100000000) true)
                            (Tree.split
                              (Tree.witness (-60607241 / 100000000) true)
                              (Tree.witness (-37 / 96) true)))
                          (Tree.witness (-60607241 / 100000000) true))
                        (Tree.witness (-60607241 / 100000000) true)))
                    (Tree.witness (-19 / 48) true))))
              (Tree.witness (48 / 11) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (96 / 23) true)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-29 / 64) true))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (192 / 47) true)
                          (Tree.witness (-41 / 64) true))
                        (Tree.witness (64 / 15) true))
                      (Tree.witness (-125 / 192) true))
                    (Tree.witness (-37 / 96) true)))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-79 / 192) true))))
              (Tree.split
                (Tree.witness (48 / 11) true)
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-25 / 64) true))))
    (Tree.witness (192 / 43) true))

private theorem cover5LLRRRRRRRRRRLLLR : Exterior false true false (⟨(-1 / 8), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4)⟩ : Box) 1 cover5LLRRRRRRRRRRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRRRRLLL : Exterior false true false (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4)⟩ : Box) 0 = (⟨(-1 / 4), (-1 / 8), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4)⟩ : Box) 0 = (⟨(-1 / 8), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRRRRLLLL) (hr.symm ▸ cover5LLRRRRRRRRRRLLLR)

private def cover5LLRRRRRRRRRRLLRTree : Tree :=
  (Tree.witness (64 / 17) true)

private theorem cover5LLRRRRRRRRRRLLR : Exterior false true false (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (3 / 4), (1)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (3 / 4), (1)⟩ : Box) 0 cover5LLRRRRRRRRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRRRRLL : Exterior false true false (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 2), (1)⟩ : Box) 4 = (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 2), (1)⟩ : Box) 4 = (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 2), (1)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRRRRLLL) (hr.symm ▸ cover5LLRRRRRRRRRRLLR)

public theorem cover5LLRRRRRRRRRRLL_checked : Exterior false true false (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 2), (1)⟩ : Box) := cover5LLRRRRRRRRRRLL
private def cover6LLLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.witness (-192 / 29) true))
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 31) true)
              (Tree.witness (-1 / 3) true))
            (Tree.witness (-192 / 25) true))
          (Tree.witness (-11 / 32) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-192 / 31) true)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover6LLLRLLL : Exterior false false true (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false false true (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 cover6LLLRLLLTree (by decide +kernel)

private def cover6LLLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 13) true)
            (Tree.split
              (Tree.witness (-48 / 7) true)
              (Tree.split
                (Tree.witness (32 / 19) false)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-96 / 13) true)))))
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 9) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 107) false)
                (Tree.witness (-48 / 5) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-1 / 4) true)
                  (Tree.witness (-64 / 33) false))
                (Tree.witness (-1638027 / 6250000) true)))))
        (Tree.witness (-96 / 13) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-192 / 7) true))
          (Tree.witness (-19 / 64) true))
        (Tree.witness (-192 / 17) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (12 / 7) false))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-32 / 5) true)
              (Tree.split
                (Tree.witness (-192 / 31) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.witness (-8) true)
              (Tree.witness (192 / 125) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 29) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-96 / 13) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-96 / 47) false)))
                  (Tree.witness (-64 / 9) true))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-8) true)))
              (Tree.split
                (Tree.witness (96 / 65) false)
                (Tree.witness (-1638027 / 6250000) true))))))
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-23 / 64) true)
            (Tree.split
              (Tree.witness (-192 / 11) true)
              (Tree.witness (-35 / 96) true)))
          (Tree.witness (-21 / 64) true)))))

private theorem cover6LLLRLLR : Exterior false false true (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false false true (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 cover6LLLRLLRTree (by decide +kernel)


private theorem cover6LLLRLL : Exterior false false true (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover6LLLRLLL) (hr.symm ▸ cover6LLLRLLR)

private def cover6LLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 25) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-32 / 5) true)
              (Tree.split
                (Tree.witness (-64 / 9) true)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (13 / 32) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-32 / 15) false)
                (Tree.witness (-71 / 192) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (67 / 192) false))
                (Tree.witness (-1638027 / 6250000) true))))))
      (Tree.witness (-17 / 48) true))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover6LLLRLRL : Exterior false false true (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false false true (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 cover6LLLRLRLTree (by decide +kernel)

private def cover6LLLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-24 / 13) false)
              (Tree.split
                (Tree.witness (-64 / 35) false)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-192 / 97) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 11) true)
            (Tree.witness (-48 / 23) false))
          (Tree.witness (-192 / 89) false)))
      (Tree.split
        (Tree.witness (-61 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-3 / 8) true)
            (Tree.split
              (Tree.witness (-24 / 11) false)
              (Tree.split
                (Tree.witness (-24 / 11) false)
                (Tree.witness (-73 / 192) true))))
          (Tree.witness (-71 / 192) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-192 / 29) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-2) false))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-64 / 9) true)
                      (Tree.witness (-48 / 23) false))
                    (Tree.witness (-32 / 15) false)))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-16 / 7) false)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (24 / 17) false)
                    (Tree.witness (-61 / 192) true)))
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.witness (-31 / 96) true)
            (Tree.split
              (Tree.witness (-192 / 89) false)
              (Tree.witness (-11 / 32) true)))))
      (Tree.witness (-17 / 48) true)))

private theorem cover6LLLRLRR : Exterior false false true (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false false true (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 cover6LLLRLRRTree (by decide +kernel)


private theorem cover6LLLRLR : Exterior false false true (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover6LLLRLRL) (hr.symm ▸ cover6LLLRLRR)


private theorem cover6LLLRL : Exterior false false true (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover6LLLRLL) (hr.symm ▸ cover6LLLRLR)

private def cover6LLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-192 / 17) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-8) true)
                (Tree.witness (-7 / 32) true))
              (Tree.witness (-96 / 11) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 7) true)
                (Tree.witness (-47 / 192) true))
              (Tree.split
                (Tree.witness (-192 / 23) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-19 / 96) true))
                  (Tree.witness (-1638027 / 6250000) true)))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-12) true)
                (Tree.witness (-41 / 192) true))
              (Tree.split
                (Tree.witness (-48 / 5) true)
                (Tree.split
                  (Tree.witness (11 / 48) false)
                  (Tree.witness (-12) true))))
            (Tree.split
              (Tree.split
                (Tree.witness (13 / 48) false)
                (Tree.witness (-15 / 64) true))
              (Tree.split
                (Tree.witness (-64 / 5) true)
                (Tree.split
                  (Tree.witness (-13 / 64) true)
                  (Tree.witness (-15 / 64) true))))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 5) true)
                (Tree.witness (-5 / 16) true))
              (Tree.witness (-192 / 17) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 5) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-192 / 19) true)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.witness (-32) true))))
    (Tree.split
      (Tree.witness (-192 / 19) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-32 / 3) true)
          (Tree.split
            (Tree.witness (-64 / 5) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 19) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-96 / 7) true)
                    (Tree.witness (3 / 16) false))
                  (Tree.witness (-64 / 5) true)))
              (Tree.witness (-192 / 11) true))))
        (Tree.witness (-192 / 13) true))))

private theorem cover6LLLRRL : Exterior false false true (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false false true (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 cover6LLLRRLTree (by decide +kernel)

private def cover6LLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 7) true)
          (Tree.witness (11 / 32) false))
        (Tree.split
          (Tree.split
            (Tree.witness (53 / 192) false)
            (Tree.witness (-12) true))
          (Tree.witness (47 / 192) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (-12) true)
          (Tree.witness (35 / 96) false))
        (Tree.witness (-192 / 7) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-7 / 32) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 7) true)
                  (Tree.witness (15 / 64) false))
                (Tree.witness (-192 / 19) true))
              (Tree.witness (-23 / 96) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (53 / 192) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (23 / 96) false)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (15 / 64) false)))
              (Tree.split
                (Tree.witness (41 / 192) false)
                (Tree.witness (-1638027 / 6250000) true)))))
        (Tree.witness (15 / 64) false))
      (Tree.split
        (Tree.witness (-21 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (55 / 192) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-192 / 11) true)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (1 / 4) false)))))

private theorem cover6LLLRRRL : Exterior false false true (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false false true (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 cover6LLLRRRLTree (by decide +kernel)

private def cover6LLLRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-192 / 17) true)
      (Tree.split
        (Tree.witness (-32 / 3) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 17) true)
            (Tree.witness (1 / 4) false))
          (Tree.witness (-192 / 11) true))))
    (Tree.witness (-192 / 13) true))

private theorem cover6LLLRRRRL : Exterior false false true (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false false true (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 3 cover6LLLRRRRLTree (by decide +kernel)

private def cover6LLLRRRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-48 / 5) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-64 / 7) true))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (7 / 32) false))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (43 / 192) false)
              (Tree.witness (-192 / 17) true))
            (Tree.witness (41 / 192) false)))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (-64 / 5) true))))
    (Tree.split
      (Tree.witness (-32 / 3) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 145) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (4 / 3) false)
                  (Tree.witness (-1 / 3) true))
                (Tree.witness (-31 / 96) true))
              (Tree.witness (192 / 145) false)))
          (Tree.split
            (Tree.witness (-96 / 7) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-12) true)
                (Tree.witness (96 / 77) false))
              (Tree.witness (96 / 77) false))))
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 17) true)
            (Tree.witness (-67 / 192) true))
          (Tree.witness (-64 / 5) true)))))

private theorem cover6LLLRRRRRLLL : Exterior false false true (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false false true (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 cover6LLLRRRRRLLLTree (by decide +kernel)

private def cover6LLLRRRRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (49 / 192) false)
            (Tree.split
              (Tree.witness (19 / 64) false)
              (Tree.split
                (Tree.witness (15 / 64) false)
                (Tree.witness (-67 / 192) true))))
          (Tree.witness (1 / 4) false))
        (Tree.witness (7 / 32) false))
      (Tree.split
        (Tree.witness (-35 / 96) true)
        (Tree.witness (55 / 192) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-65 / 192) true)
          (Tree.witness (41 / 192) false))
        (Tree.witness (3 / 16) false))
      (Tree.witness (-35 / 96) true)))

private theorem cover6LLLRRRRRLLRL : Exterior false false true (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false false true (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 cover6LLLRRRRRLLRLTree (by decide +kernel)

private def cover6LLLRRRRRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 89) false)
              (Tree.split
                (Tree.witness (9 / 32) false)
                (Tree.witness (-192 / 85) false)))
            (Tree.witness (-24 / 11) false))
          (Tree.witness (-16 / 7) false))
        (Tree.split
          (Tree.witness (-96 / 7) true)
          (Tree.witness (47 / 192) false)))
      (Tree.witness (-50000000 / 18699419) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-17 / 48) true)
                  (Tree.witness (41 / 192) false))
                (Tree.witness (-71 / 192) true))
              (Tree.witness (-71 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 145) false)
                (Tree.witness (-16 / 7) false))
              (Tree.witness (64 / 49) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (41 / 192) false)
                (Tree.witness (-37 / 96) true))
              (Tree.witness (-25 / 64) true))
            (Tree.split
              (Tree.witness (-192 / 83) false)
              (Tree.split
                (Tree.witness (64 / 49) false)
                (Tree.witness (-77 / 192) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (5 / 24) false)
            (Tree.split
              (Tree.split
                (Tree.witness (41 / 192) false)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) false)
                  (Tree.witness (5 / 24) false)))
              (Tree.witness (192 / 155) false)))
          (Tree.witness (5 / 24) false)))
      (Tree.split
        (Tree.witness (-37 / 96) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-12) true)
              (Tree.witness (-77 / 192) true))
            (Tree.split
              (Tree.witness (-50000000 / 18699419) false)
              (Tree.split
                (Tree.witness (64 / 55) false)
                (Tree.witness (-27 / 64) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (13 / 64) false)
                (Tree.witness (-50000000 / 18699419) false))
              (Tree.witness (-27 / 64) true))
            (Tree.split
              (Tree.witness (-50000000 / 18699419) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) false)
                  (Tree.witness (3 / 16) false))
                (Tree.witness (-50000000 / 18699419) false))))))))

private theorem cover6LLLRRRRRLLRR : Exterior false false true (⟨(-1 / 4), (0), (-1 / 4), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false false true (⟨(-1 / 4), (0), (-1 / 4), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 cover6LLLRRRRRLLRRTree (by decide +kernel)


private theorem cover6LLLRRRRRLLR : Exterior false false true (⟨(-1 / 4), (0), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 4), (0), (-1 / 4), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(-1 / 4), (0), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover6LLLRRRRRLLRL) (hr.symm ▸ cover6LLLRRRRRLLRR)


private theorem cover6LLLRRRRRLL : Exterior false false true (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 4), (0), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover6LLLRRRRRLLL) (hr.symm ▸ cover6LLLRRRRRLLR)

private def cover6LLLRRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 11) true)
        (Tree.split
          (Tree.witness (3 / 16) false)
          (Tree.witness (-32) true)))
      (Tree.split
        (Tree.witness (-16) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 5) true)
              (Tree.witness (5 / 24) false))
            (Tree.witness (37 / 192) false))
          (Tree.witness (-96 / 5) true))))
    (Tree.split
      (Tree.witness (41 / 192) false)
      (Tree.split
        (Tree.split
          (Tree.witness (41 / 192) false)
          (Tree.witness (-96 / 5) true))
        (Tree.split
          (Tree.witness (35 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-24) true)
              (Tree.witness (13 / 64) false))
            (Tree.witness (35 / 192) false))))))

private theorem cover6LLLRRRRRLR : Exterior false false true (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound false false true (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 0 cover6LLLRRRRRLRTree (by decide +kernel)


private theorem cover6LLLRRRRRL : Exterior false false true (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover6LLLRRRRRLL) (hr.symm ▸ cover6LLLRRRRRLR)

private def cover6LLLRRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-12) true)
          (Tree.witness (-79 / 192) true))
        (Tree.split
          (Tree.witness (-64 / 5) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-79 / 192) true)
              (Tree.witness (-96 / 7) true))
            (Tree.witness (-83 / 192) true))))
      (Tree.split
        (Tree.witness (-37 / 96) true)
        (Tree.split
          (Tree.witness (-50000000 / 18699419) false)
          (Tree.witness (-5 / 12) true))))
    (Tree.split
      (Tree.witness (-64 / 3) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 3) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-19 / 48) true)
              (Tree.witness (35 / 192) false))
            (Tree.witness (-5 / 12) true)))
        (Tree.witness (-192 / 5) true))))

private theorem cover6LLLRRRRRR : Exterior false false true (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) :=
  check_sound false false true (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) 4 cover6LLLRRRRRRTree (by decide +kernel)


private theorem cover6LLLRRRRR : Exterior false false true (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover6LLLRRRRRL) (hr.symm ▸ cover6LLLRRRRRR)


private theorem cover6LLLRRRR : Exterior false false true (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover6LLLRRRRL) (hr.symm ▸ cover6LLLRRRRR)


private theorem cover6LLLRRR : Exterior false false true (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover6LLLRRRL) (hr.symm ▸ cover6LLLRRRR)


private theorem cover6LLLRR : Exterior false false true (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover6LLLRRL) (hr.symm ▸ cover6LLLRRR)


private theorem cover6LLLR : Exterior false false true (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover6LLLRL) (hr.symm ▸ cover6LLLRR)

public theorem cover6LLLR_checked : Exterior false false true (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) := cover6LLLR

end CFM.Six.PhaseCover
