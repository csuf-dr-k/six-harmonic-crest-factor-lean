module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover4LRLLLRLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (64) true)
          (Tree.split
            (Tree.witness (-5 / 16) true)
            (Tree.witness (9 / 16) false)))
        (Tree.split
          (Tree.witness (96) true)
          (Tree.witness (-192 / 89) false)))
      (Tree.witness (13 / 24) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 33) false)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-61 / 192) true)
                (Tree.witness (32 / 17) false))
              (Tree.witness (-65 / 192) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (-17 / 48) true)
            (Tree.split
              (Tree.witness (192 / 5) true)
              (Tree.witness (-11 / 32) true)))
          (Tree.witness (-11 / 32) true)))
      (Tree.split
        (Tree.witness (192 / 95) false)
        (Tree.split
          (Tree.witness (24) true)
          (Tree.split
            (Tree.witness (-3 / 8) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-1 / 3) true)
                (Tree.witness (49 / 96) false))
              (Tree.witness (-17 / 48) true)))))))

private theorem cover4LRLLLRLLLLLL : Exterior false true true (⟨(-1 / 2), (-1 / 4), (0), (1 / 4), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true true (⟨(-1 / 2), (-1 / 4), (0), (1 / 4), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 2 cover4LRLLLRLLLLLLTree (by decide +kernel)

private def cover4LRLLLRLLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (9 / 16) false)
        (Tree.witness (-96 / 43) false))
      (Tree.witness (17 / 32) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (24) true)
                  (Tree.witness (-96 / 91) true))
                (Tree.witness (7 / 12) false))
              (Tree.witness (192 / 13) true))
            (Tree.split
              (Tree.witness (37 / 64) false)
              (Tree.split
                (Tree.witness (-64 / 63) true)
                (Tree.witness (192 / 13) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 191) true)
                (Tree.witness (107 / 192) false))
              (Tree.split
                (Tree.witness (-29 / 96) true)
                (Tree.witness (192 / 19) true)))
            (Tree.witness (-64 / 63) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-16 / 15) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 5) true)
                    (Tree.witness (-64 / 29) false))
                  (Tree.witness (-192 / 89) false)))
              (Tree.split
                (Tree.witness (-64 / 59) true)
                (Tree.witness (12 / 7) false)))
            (Tree.witness (-16 / 15) true))
          (Tree.witness (-192 / 83) false)))
      (Tree.split
        (Tree.witness (64 / 7) true)
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 5) true)
            (Tree.split
              (Tree.witness (17 / 32) false)
              (Tree.witness (192 / 113) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (101 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 53) false)
                  (Tree.witness (-96 / 41) false))
                (Tree.witness (24 / 13) false)))
            (Tree.split
              (Tree.witness (33 / 64) false)
              (Tree.split
                (Tree.witness (-96 / 89) true)
                (Tree.witness (25 / 48) false))))))))

private theorem cover4LRLLLRLLLLLR : Exterior false true true (⟨(-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true true (⟨(-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 2 cover4LRLLLRLLLLLRTree (by decide +kernel)


private theorem cover4LRLLLRLLLLL : Exterior false true true (⟨(-1 / 2), (-1 / 4), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(-1 / 2), (-1 / 4), (0), (1 / 4), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1 / 2), (-1 / 4), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 1 (hl.symm ▸ cover4LRLLLRLLLLLL) (hr.symm ▸ cover4LRLLLRLLLLLR)

private def cover4LRLLLRLLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-65 / 192) true)
            (Tree.witness (9 / 16) false))
          (Tree.split
            (Tree.witness (-65 / 192) true)
            (Tree.witness (-1) true)))
        (Tree.witness (-64 / 31) false))
      (Tree.witness (17 / 32) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-31 / 96) true)
          (Tree.split
            (Tree.witness (-23 / 64) true)
            (Tree.witness (-48 / 47) true)))
        (Tree.witness (-17 / 48) true))
      (Tree.split
        (Tree.split
          (Tree.witness (24 / 13) false)
          (Tree.split
            (Tree.witness (-23 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (109 / 192) false)
                  (Tree.witness (53 / 96) false))
                (Tree.witness (101 / 192) false))
              (Tree.split
                (Tree.witness (-11 / 32) true)
                (Tree.witness (192 / 97) false)))))
        (Tree.split
          (Tree.split
            (Tree.witness (-25 / 64) true)
            (Tree.split
              (Tree.witness (25 / 48) false)
              (Tree.witness (-3 / 8) true)))
          (Tree.split
            (Tree.witness (-19 / 48) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-35 / 96) true)
                (Tree.witness (1 / 2) false))
              (Tree.witness (-73 / 192) true)))))))

private theorem cover4LRLLLRLLLLRL : Exterior false true true (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true true (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 2 cover4LRLLLRLLLLRLTree (by decide +kernel)

private def cover4LRLLLRLLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-64 / 63) true)
      (Tree.witness (25 / 48) false))
    (Tree.split
      (Tree.witness (-24 / 23) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (17 / 32) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 17) true)
                  (Tree.split
                    (Tree.witness (32 / 3) true)
                    (Tree.witness (-192 / 185) true)))
                (Tree.witness (13 / 24) false)))
            (Tree.witness (35 / 64) false))
          (Tree.split
            (Tree.split
              (Tree.witness (35 / 64) false)
              (Tree.split
                (Tree.witness (-192 / 191) true)
                (Tree.witness (9 / 16) false)))
            (Tree.witness (-1) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25 / 48) false)
              (Tree.split
                (Tree.witness (-31 / 96) true)
                (Tree.witness (25 / 48) false)))
            (Tree.split
              (Tree.witness (49 / 96) false)
              (Tree.split
                (Tree.witness (-192 / 185) true)
                (Tree.witness (49 / 96) false))))
          (Tree.split
            (Tree.split
              (Tree.witness (101 / 192) false)
              (Tree.split
                (Tree.witness (-50000000 / 18699419) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (101 / 192) false)
                    (Tree.witness (-32 / 31) true))
                  (Tree.witness (-50000000 / 18699419) false))))
            (Tree.witness (-192 / 187) true))))))

private theorem cover4LRLLLRLLLLRR : Exterior false true true (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true true (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 2 cover4LRLLLRLLLLRRTree (by decide +kernel)


private theorem cover4LRLLLRLLLLR : Exterior false true true (⟨(-1 / 4), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1 / 4), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 1 (hl.symm ▸ cover4LRLLLRLLLLRL) (hr.symm ▸ cover4LRLLLRLLLLRR)


private theorem cover4LRLLLRLLLL : Exterior false true true (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(-1 / 2), (-1 / 4), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(-1 / 4), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 0 (hl.symm ▸ cover4LRLLLRLLLLL) (hr.symm ▸ cover4LRLLLRLLLLR)

private def cover4LRLLLRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 89) false)
          (Tree.split
            (Tree.split
              (Tree.witness (64) true)
              (Tree.split
                (Tree.witness (-77 / 192) true)
                (Tree.witness (-64 / 29) false)))
            (Tree.witness (-96 / 41) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (-67 / 192) true)
            (Tree.witness (-50000000 / 18699419) false))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 7) true)
              (Tree.witness (-73 / 192) true))
            (Tree.witness (48) true))))
      (Tree.split
        (Tree.witness (-96 / 41) false)
        (Tree.split
          (Tree.witness (-50000000 / 18699419) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 3) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) false)
                    (Tree.split
                      (Tree.witness (97 / 192) false)
                      (Tree.witness (-50000000 / 18699419) false)))
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) false)
                    (Tree.split
                      (Tree.witness (64 / 37) false)
                      (Tree.witness (-50000000 / 18699419) false)))))
              (Tree.witness (-32 / 13) false))
            (Tree.witness (-50000000 / 18699419) false)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-96 / 43) false)
        (Tree.witness (-73 / 192) true))
      (Tree.witness (-50000000 / 18699419) false)))

private theorem cover4LRLLLRLLLR : Exterior false true true (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true true (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 0 cover4LRLLLRLLLRTree (by decide +kernel)


private theorem cover4LRLLLRLLL : Exterior false true true (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover4LRLLLRLLLL) (hr.symm ▸ cover4LRLLLRLLLR)

private def cover4LRLLLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (48 / 25) false)
        (Tree.witness (103 / 192) false))
      (Tree.split
        (Tree.witness (13 / 24) false)
        (Tree.witness (101 / 192) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (91 / 192) false)
              (Tree.split
                (Tree.witness (64) true)
                (Tree.witness (-41 / 96) true)))
            (Tree.witness (7 / 16) false))
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 19) false)
              (Tree.split
                (Tree.witness (24) true)
                (Tree.witness (-83 / 192) true)))
            (Tree.witness (11 / 24) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (91 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (91 / 192) false)
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) false)
                      (Tree.witness (85 / 192) false)))
                  (Tree.split
                    (Tree.witness (15 / 32) false)
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) false)
                      (Tree.witness (85 / 192) false))))
                (Tree.witness (11 / 24) false)))
            (Tree.witness (85 / 192) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (12) true)
                  (Tree.split
                    (Tree.witness (23 / 48) false)
                    (Tree.witness (192 / 17) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (91 / 192) false)
                    (Tree.witness (32 / 19) false))
                  (Tree.witness (31 / 64) false)))
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 11) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) false)
                      (Tree.witness (89 / 192) false))
                    (Tree.witness (12) true)))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) false)
                      (Tree.witness (7 / 16) false))
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) false)
                      (Tree.split
                        (Tree.witness (29 / 64) false)
                        (Tree.witness (-50000000 / 18699419) false))))
                  (Tree.witness (-50000000 / 18699419) false))))
            (Tree.witness (89 / 192) false))))
      (Tree.split
        (Tree.split
          (Tree.witness (29 / 64) false)
          (Tree.split
            (Tree.split
              (Tree.witness (23 / 48) false)
              (Tree.witness (-29 / 64) true))
            (Tree.witness (7 / 16) false)))
        (Tree.split
          (Tree.witness (29 / 64) false)
          (Tree.split
            (Tree.split
              (Tree.witness (23 / 48) false)
              (Tree.witness (-50000000 / 18699419) false))
            (Tree.witness (7 / 16) false))))))

private theorem cover4LRLLLRLLR : Exterior false true true (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) :=
  check_sound false true true (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 cover4LRLLLRLLRTree (by decide +kernel)


private theorem cover4LRLLLRLL : Exterior false true true (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover4LRLLLRLLL) (hr.symm ▸ cover4LRLLLRLLR)

private def cover4LRLLLRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-31 / 96) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 5) true)
              (Tree.split
                (Tree.witness (-21 / 64) true)
                (Tree.split
                  (Tree.witness (-96 / 89) true)
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.split
              (Tree.split
                (Tree.witness (-65 / 192) true)
                (Tree.split
                  (Tree.witness (-192 / 175) true)
                  (Tree.witness (-65 / 192) true)))
              (Tree.witness (-61 / 192) true)))
          (Tree.split
            (Tree.witness (32 / 3) true)
            (Tree.split
              (Tree.witness (16 / 9) false)
              (Tree.split
                (Tree.witness (-1 / 3) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (64 / 7) true)
                      (Tree.witness (-48 / 43) true))
                    (Tree.witness (192 / 23) true))
                  (Tree.witness (-65 / 192) true))))))
        (Tree.witness (-21 / 64) true)))
    (Tree.split
      (Tree.witness (-23 / 64) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-19 / 64) true)
              (Tree.witness (-96 / 91) true))
            (Tree.witness (-1 / 3) true))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 23) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-21 / 64) true)
                    (Tree.witness (24 / 13) false))
                  (Tree.witness (-23 / 64) true))
                (Tree.split
                  (Tree.witness (-24 / 23) true)
                  (Tree.split
                    (Tree.witness (-1 / 3) true)
                    (Tree.witness (8) true)))))
            (Tree.split
              (Tree.split
                (Tree.witness (-23 / 64) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 181) true)
                    (Tree.split
                      (Tree.witness (8) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-23 / 64) true)
                          (Tree.witness (-64 / 59) true))
                        (Tree.witness (-64 / 59) true))))
                  (Tree.witness (-17 / 48) true)))
              (Tree.split
                (Tree.witness (-35 / 96) true)
                (Tree.witness (-32 / 29) true)))))
        (Tree.witness (-23 / 64) true))))

private theorem cover4LRLLLRLRLL : Exterior false true true (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true true (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 0 cover4LRLLLRLRLLTree (by decide +kernel)

private def cover4LRLLLRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-73 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-17 / 48) true)
                (Tree.witness (-8 / 7) true))
              (Tree.witness (-11 / 32) true))
            (Tree.witness (-50000000 / 18699419) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 29) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 115) false)
                      (Tree.witness (-50000000 / 18699419) false))
                    (Tree.witness (192 / 115) false))
                  (Tree.witness (96 / 59) false)))
              (Tree.split
                (Tree.witness (-73 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (12 / 7) false)
                        (Tree.witness (-50000000 / 18699419) false))
                      (Tree.witness (-50000000 / 18699419) false)))
                  (Tree.witness (-3 / 8) true))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) false)
                  (Tree.witness (-13 / 32) true))
                (Tree.witness (-50000000 / 18699419) false))
              (Tree.witness (-50000000 / 18699419) false))))
        (Tree.witness (-3 / 8) true)))
    (Tree.split
      (Tree.witness (-77 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-25 / 64) true)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) false)
                  (Tree.witness (-37 / 96) true)))
              (Tree.witness (-71 / 192) true))
            (Tree.witness (-50000000 / 18699419) false)))
        (Tree.witness (-19 / 48) true))))

private theorem cover4LRLLLRLRLR : Exterior false true true (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true true (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 0 cover4LRLLLRLRLRTree (by decide +kernel)


private theorem cover4LRLLLRLRL : Exterior false true true (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover4LRLLLRLRLL) (hr.symm ▸ cover4LRLLLRLRLR)

private def cover4LRLLLRLRRLTree : Tree :=
  (Tree.split
    (Tree.witness (16 / 9) false)
    (Tree.split
      (Tree.witness (16 / 9) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 11) true)
            (Tree.split
              (Tree.witness (192 / 109) false)
              (Tree.split
                (Tree.witness (192 / 107) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (17 / 32) false)
                      (Tree.split
                        (Tree.witness (33 / 64) false)
                        (Tree.witness (-192 / 179) true)))
                    (Tree.witness (95 / 192) false))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 25) true)
                      (Tree.witness (-3 / 8) true))
                    (Tree.witness (64 / 9) true))))))
          (Tree.witness (32 / 5) true))
        (Tree.witness (96 / 59) false))))

private theorem cover4LRLLLRLRRL : Exterior false true true (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true true (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 cover4LRLLLRLRRLTree (by decide +kernel)

private def cover4LRLLLRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 35) false)
            (Tree.witness (-41 / 96) true))
          (Tree.witness (16 / 9) false))
        (Tree.witness (192 / 119) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 39) false)
            (Tree.split
              (Tree.split
                (Tree.witness (12) true)
                (Tree.split
                  (Tree.witness (12) true)
                  (Tree.witness (192 / 121) false)))
              (Tree.split
                (Tree.witness (-5 / 12) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) false)
                    (Tree.split
                      (Tree.witness (48 / 29) false)
                      (Tree.witness (-50000000 / 18699419) false)))
                  (Tree.split
                    (Tree.witness (-79 / 192) true)
                    (Tree.witness (96 / 61) false))))))
          (Tree.witness (64 / 39) false))
        (Tree.witness (192 / 127) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-27 / 64) true)
          (Tree.split
            (Tree.witness (24 / 13) false)
            (Tree.witness (-91 / 192) true)))
        (Tree.witness (-85 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-19 / 48) true)
                    (Tree.witness (23 / 48) false))
                  (Tree.witness (-79 / 192) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (12 / 7) false)
                        (Tree.witness (49 / 96) false))
                      (Tree.witness (-50000000 / 18699419) false))
                    (Tree.witness (91 / 192) false))
                  (Tree.split
                    (Tree.witness (-37 / 96) true)
                    (Tree.witness (12 / 7) false))))
              (Tree.split
                (Tree.witness (-19 / 48) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) false)
                    (Tree.witness (91 / 192) false))
                  (Tree.witness (-73 / 192) true))))
            (Tree.split
              (Tree.split
                (Tree.witness (-7 / 16) true)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) false)
                  (Tree.witness (-41 / 96) true)))
              (Tree.witness (-27 / 64) true)))
          (Tree.split
            (Tree.witness (192 / 113) false)
            (Tree.split
              (Tree.split
                (Tree.witness (8 / 5) false)
                (Tree.split
                  (Tree.witness (83 / 192) false)
                  (Tree.witness (192 / 121) false)))
              (Tree.split
                (Tree.witness (-43 / 96) true)
                (Tree.split
                  (Tree.witness (27 / 64) false)
                  (Tree.split
                    (Tree.witness (-85 / 192) true)
                    (Tree.witness (5 / 12) false)))))))
        (Tree.split
          (Tree.witness (-79 / 192) true)
          (Tree.witness (32 / 21) false)))))

private theorem cover4LRLLLRLRRR : Exterior false true true (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true true (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 cover4LRLLLRLRRRTree (by decide +kernel)


private theorem cover4LRLLLRLRR : Exterior false true true (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover4LRLLLRLRRL) (hr.symm ▸ cover4LRLLLRLRRR)


private theorem cover4LRLLLRLR : Exterior false true true (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover4LRLLLRLRL) (hr.symm ▸ cover4LRLLLRLRR)


private theorem cover4LRLLLRL : Exterior false true true (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover4LRLLLRLL) (hr.symm ▸ cover4LRLLLRLR)

public theorem cover4LRLLLRL_checked : Exterior false true true (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := cover4LRLLLRL
private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRRLLLTree : Tree :=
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
                    (Tree.split
                      (Tree.witness (-115 / 192) true)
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
                      (Tree.witness (-115 / 192) true)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-8 / 3) true))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.witness (-115 / 192) true)))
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
                  (Tree.witness (-29 / 48) true)))))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-1638027 / 6250000) true)
                            (Tree.witness (25000000 / 5300587) true))
                          (Tree.witness (-60607241 / 100000000) true))))
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRRLLL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (17 / 32), (35 / 64), (7 / 32), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (17 / 32), (35 / 64), (7 / 32), (1 / 4)⟩ : Box) 4 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRRLLRTree : Tree :=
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
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.witness (-60607241 / 100000000) true)))
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.witness (15679283 / 100000000) false))))))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-60607241 / 100000000) true)))))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-8 / 3) true)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.witness (15679283 / 100000000) false)))))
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
                            (Tree.witness (-1638027 / 6250000) true)
                            (Tree.witness (-29 / 48) true))
                          (Tree.witness (-60607241 / 100000000) true)))
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-1638027 / 6250000) true)
                            (Tree.split
                              (Tree.witness (15679283 / 100000000) false)
                              (Tree.witness (-60607241 / 100000000) true)))
                          (Tree.witness (15679283 / 100000000) false))))
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))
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
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRRLLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 4 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRRLL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (17 / 32), (35 / 64), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRRLLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRRLRTree : Tree :=
  (Tree.witness (-60607241 / 100000000) true)

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRRLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (33 / 64), (17 / 32), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (33 / 64), (17 / 32), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 3 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 2 = (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 2 = (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (33 / 64), (17 / 32), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRRLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRRRTree : Tree :=
  (Tree.witness (-60607241 / 100000000) true)

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 2 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 1 = (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 1 = (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRRR)

public theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRR_checked : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) := cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (25000000 / 5300587) true))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (25000000 / 5300587) true))
          (Tree.witness (15679283 / 100000000) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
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
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (25000000 / 5300587) true))))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-50000000 / 38852541) false)))))))
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (25000000 / 5300587) true)))))))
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
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-50000000 / 38852541) false)))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.witness (15679283 / 100000000) false))))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLLLLLL : Exterior false true false (⟨(-23 / 128), (-735 / 4096), (-395 / 1024), (-1579 / 4096), (131 / 256), (1049 / 2048), (295 / 512), (1181 / 2048), (261 / 1024), (523 / 2048)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-735 / 4096), (-395 / 1024), (-1579 / 4096), (131 / 256), (1049 / 2048), (295 / 512), (1181 / 2048), (261 / 1024), (523 / 2048)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLLLLLRTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.witness (5 / 32) false)
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (25000000 / 5300587) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLLLLLR : Exterior false true false (⟨(-23 / 128), (-735 / 4096), (-1579 / 4096), (-789 / 2048), (131 / 256), (1049 / 2048), (295 / 512), (1181 / 2048), (261 / 1024), (523 / 2048)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-735 / 4096), (-1579 / 4096), (-789 / 2048), (131 / 256), (1049 / 2048), (295 / 512), (1181 / 2048), (261 / 1024), (523 / 2048)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLLLLL : Exterior false true false (⟨(-23 / 128), (-735 / 4096), (-395 / 1024), (-789 / 2048), (131 / 256), (1049 / 2048), (295 / 512), (1181 / 2048), (261 / 1024), (523 / 2048)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-735 / 4096), (-395 / 1024), (-789 / 2048), (131 / 256), (1049 / 2048), (295 / 512), (1181 / 2048), (261 / 1024), (523 / 2048)⟩ : Box) 1 = (⟨(-23 / 128), (-735 / 4096), (-395 / 1024), (-1579 / 4096), (131 / 256), (1049 / 2048), (295 / 512), (1181 / 2048), (261 / 1024), (523 / 2048)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-735 / 4096), (-395 / 1024), (-789 / 2048), (131 / 256), (1049 / 2048), (295 / 512), (1181 / 2048), (261 / 1024), (523 / 2048)⟩ : Box) 1 = (⟨(-23 / 128), (-735 / 4096), (-1579 / 4096), (-789 / 2048), (131 / 256), (1049 / 2048), (295 / 512), (1181 / 2048), (261 / 1024), (523 / 2048)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-735 / 4096), (-395 / 1024), (-789 / 2048), (131 / 256), (1049 / 2048), (295 / 512), (1181 / 2048), (261 / 1024), (523 / 2048)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLLLLRTree : Tree :=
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
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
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
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (15679283 / 100000000) false)))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLLLLR : Exterior false true false (⟨(-735 / 4096), (-367 / 2048), (-395 / 1024), (-789 / 2048), (131 / 256), (1049 / 2048), (295 / 512), (1181 / 2048), (261 / 1024), (523 / 2048)⟩ : Box) :=
  check_sound false true false (⟨(-735 / 4096), (-367 / 2048), (-395 / 1024), (-789 / 2048), (131 / 256), (1049 / 2048), (295 / 512), (1181 / 2048), (261 / 1024), (523 / 2048)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLLLL : Exterior false true false (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-789 / 2048), (131 / 256), (1049 / 2048), (295 / 512), (1181 / 2048), (261 / 1024), (523 / 2048)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-789 / 2048), (131 / 256), (1049 / 2048), (295 / 512), (1181 / 2048), (261 / 1024), (523 / 2048)⟩ : Box) 0 = (⟨(-23 / 128), (-735 / 4096), (-395 / 1024), (-789 / 2048), (131 / 256), (1049 / 2048), (295 / 512), (1181 / 2048), (261 / 1024), (523 / 2048)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-789 / 2048), (131 / 256), (1049 / 2048), (295 / 512), (1181 / 2048), (261 / 1024), (523 / 2048)⟩ : Box) 0 = (⟨(-735 / 4096), (-367 / 2048), (-395 / 1024), (-789 / 2048), (131 / 256), (1049 / 2048), (295 / 512), (1181 / 2048), (261 / 1024), (523 / 2048)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-789 / 2048), (131 / 256), (1049 / 2048), (295 / 512), (1181 / 2048), (261 / 1024), (523 / 2048)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLLLRTree : Tree :=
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
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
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
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (25000000 / 5300587) true))))))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.witness (15679283 / 100000000) false))))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLLLR : Exterior false true false (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-789 / 2048), (131 / 256), (1049 / 2048), (295 / 512), (1181 / 2048), (523 / 2048), (131 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-789 / 2048), (131 / 256), (1049 / 2048), (295 / 512), (1181 / 2048), (523 / 2048), (131 / 512)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLLL : Exterior false true false (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-789 / 2048), (131 / 256), (1049 / 2048), (295 / 512), (1181 / 2048), (261 / 1024), (131 / 512)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-789 / 2048), (131 / 256), (1049 / 2048), (295 / 512), (1181 / 2048), (261 / 1024), (131 / 512)⟩ : Box) 4 = (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-789 / 2048), (131 / 256), (1049 / 2048), (295 / 512), (1181 / 2048), (261 / 1024), (523 / 2048)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-789 / 2048), (131 / 256), (1049 / 2048), (295 / 512), (1181 / 2048), (261 / 1024), (131 / 512)⟩ : Box) 4 = (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-789 / 2048), (131 / 256), (1049 / 2048), (295 / 512), (1181 / 2048), (523 / 2048), (131 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-789 / 2048), (131 / 256), (1049 / 2048), (295 / 512), (1181 / 2048), (261 / 1024), (131 / 512)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLLRTree : Tree :=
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
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false))))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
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
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (25000000 / 5300587) true)))))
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
            (Tree.witness (15679283 / 100000000) false))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLLR : Exterior false true false (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-789 / 2048), (131 / 256), (1049 / 2048), (1181 / 2048), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-789 / 2048), (131 / 256), (1049 / 2048), (1181 / 2048), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLL : Exterior false true false (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-789 / 2048), (131 / 256), (1049 / 2048), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-789 / 2048), (131 / 256), (1049 / 2048), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) 3 = (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-789 / 2048), (131 / 256), (1049 / 2048), (295 / 512), (1181 / 2048), (261 / 1024), (131 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-789 / 2048), (131 / 256), (1049 / 2048), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) 3 = (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-789 / 2048), (131 / 256), (1049 / 2048), (1181 / 2048), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-789 / 2048), (131 / 256), (1049 / 2048), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-50000000 / 38852541) false)
    (Tree.split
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
                        (Tree.witness (-50000000 / 38852541) false)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (15679283 / 100000000) false)
                            (Tree.witness (-50000000 / 38852541) false))
                          (Tree.witness (-60607241 / 100000000) true))))
                    (Tree.witness (-192 / 149) false))
                  (Tree.witness (-50000000 / 38852541) false))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-50000000 / 38852541) false)
                      (Tree.split
                        (Tree.witness (-192 / 149) false)
                        (Tree.witness (-60607241 / 100000000) true)))
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.split
                        (Tree.witness (-50000000 / 38852541) false)
                        (Tree.witness (15679283 / 100000000) false))))
                  (Tree.witness (-50000000 / 38852541) false)))
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (-192 / 149) false)
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (-50000000 / 38852541) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (-192 / 149) false)
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (-50000000 / 38852541) false))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRLL : Exterior false true false (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (295 / 512), (1181 / 2048), (261 / 1024), (523 / 2048)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (295 / 512), (1181 / 2048), (261 / 1024), (523 / 2048)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 149) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-50000000 / 38852541) false))))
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
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-50000000 / 38852541) false))))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.witness (-192 / 149) false))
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
        (Tree.witness (-50000000 / 38852541) false))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRLRL : Exterior false true false (⟨(-23 / 128), (-735 / 4096), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (295 / 512), (1181 / 2048), (523 / 2048), (131 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-735 / 4096), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (295 / 512), (1181 / 2048), (523 / 2048), (131 / 512)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRLRRLLLLLTree : Tree :=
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
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 149) false)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (-192 / 149) false)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-192 / 149) false))))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRLRRLLLLL : Exterior false true false (⟨(-735 / 4096), (-1469 / 8192), (-395 / 1024), (-1579 / 4096), (1049 / 2048), (2099 / 4096), (295 / 512), (2361 / 4096), (523 / 2048), (1047 / 4096)⟩ : Box) :=
  check_sound false true false (⟨(-735 / 4096), (-1469 / 8192), (-395 / 1024), (-1579 / 4096), (1049 / 2048), (2099 / 4096), (295 / 512), (2361 / 4096), (523 / 2048), (1047 / 4096)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRLRRLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRLRRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.witness (5 / 32) false))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 149) false)
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.witness (5 / 32) false)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (-60607241 / 100000000) true)))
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

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRLRRLLLLR : Exterior false true false (⟨(-1469 / 8192), (-367 / 2048), (-395 / 1024), (-1579 / 4096), (1049 / 2048), (2099 / 4096), (295 / 512), (2361 / 4096), (523 / 2048), (1047 / 4096)⟩ : Box) :=
  check_sound false true false (⟨(-1469 / 8192), (-367 / 2048), (-395 / 1024), (-1579 / 4096), (1049 / 2048), (2099 / 4096), (295 / 512), (2361 / 4096), (523 / 2048), (1047 / 4096)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRLRRLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRLRRLLLL : Exterior false true false (⟨(-735 / 4096), (-367 / 2048), (-395 / 1024), (-1579 / 4096), (1049 / 2048), (2099 / 4096), (295 / 512), (2361 / 4096), (523 / 2048), (1047 / 4096)⟩ : Box) := by
  have hl : left (⟨(-735 / 4096), (-367 / 2048), (-395 / 1024), (-1579 / 4096), (1049 / 2048), (2099 / 4096), (295 / 512), (2361 / 4096), (523 / 2048), (1047 / 4096)⟩ : Box) 0 = (⟨(-735 / 4096), (-1469 / 8192), (-395 / 1024), (-1579 / 4096), (1049 / 2048), (2099 / 4096), (295 / 512), (2361 / 4096), (523 / 2048), (1047 / 4096)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-735 / 4096), (-367 / 2048), (-395 / 1024), (-1579 / 4096), (1049 / 2048), (2099 / 4096), (295 / 512), (2361 / 4096), (523 / 2048), (1047 / 4096)⟩ : Box) 0 = (⟨(-1469 / 8192), (-367 / 2048), (-395 / 1024), (-1579 / 4096), (1049 / 2048), (2099 / 4096), (295 / 512), (2361 / 4096), (523 / 2048), (1047 / 4096)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-735 / 4096), (-367 / 2048), (-395 / 1024), (-1579 / 4096), (1049 / 2048), (2099 / 4096), (295 / 512), (2361 / 4096), (523 / 2048), (1047 / 4096)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRLRRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRLRRLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRLRRLLLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRLRRLLLR : Exterior false true false (⟨(-735 / 4096), (-367 / 2048), (-395 / 1024), (-1579 / 4096), (1049 / 2048), (2099 / 4096), (295 / 512), (2361 / 4096), (1047 / 4096), (131 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-735 / 4096), (-367 / 2048), (-395 / 1024), (-1579 / 4096), (1049 / 2048), (2099 / 4096), (295 / 512), (2361 / 4096), (1047 / 4096), (131 / 512)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRLRRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRLRRLLL : Exterior false true false (⟨(-735 / 4096), (-367 / 2048), (-395 / 1024), (-1579 / 4096), (1049 / 2048), (2099 / 4096), (295 / 512), (2361 / 4096), (523 / 2048), (131 / 512)⟩ : Box) := by
  have hl : left (⟨(-735 / 4096), (-367 / 2048), (-395 / 1024), (-1579 / 4096), (1049 / 2048), (2099 / 4096), (295 / 512), (2361 / 4096), (523 / 2048), (131 / 512)⟩ : Box) 4 = (⟨(-735 / 4096), (-367 / 2048), (-395 / 1024), (-1579 / 4096), (1049 / 2048), (2099 / 4096), (295 / 512), (2361 / 4096), (523 / 2048), (1047 / 4096)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-735 / 4096), (-367 / 2048), (-395 / 1024), (-1579 / 4096), (1049 / 2048), (2099 / 4096), (295 / 512), (2361 / 4096), (523 / 2048), (131 / 512)⟩ : Box) 4 = (⟨(-735 / 4096), (-367 / 2048), (-395 / 1024), (-1579 / 4096), (1049 / 2048), (2099 / 4096), (295 / 512), (2361 / 4096), (1047 / 4096), (131 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-735 / 4096), (-367 / 2048), (-395 / 1024), (-1579 / 4096), (1049 / 2048), (2099 / 4096), (295 / 512), (2361 / 4096), (523 / 2048), (131 / 512)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRLRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRLRRLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRLRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (-192 / 149) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-50000000 / 38852541) false)))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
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
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.split
          (Tree.witness (5 / 32) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-192 / 149) false)))
                (Tree.witness (5 / 32) false)))
            (Tree.witness (15679283 / 100000000) false)))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRLRRLLR : Exterior false true false (⟨(-735 / 4096), (-367 / 2048), (-395 / 1024), (-1579 / 4096), (1049 / 2048), (2099 / 4096), (2361 / 4096), (1181 / 2048), (523 / 2048), (131 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-735 / 4096), (-367 / 2048), (-395 / 1024), (-1579 / 4096), (1049 / 2048), (2099 / 4096), (2361 / 4096), (1181 / 2048), (523 / 2048), (131 / 512)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRLRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRLRRLL : Exterior false true false (⟨(-735 / 4096), (-367 / 2048), (-395 / 1024), (-1579 / 4096), (1049 / 2048), (2099 / 4096), (295 / 512), (1181 / 2048), (523 / 2048), (131 / 512)⟩ : Box) := by
  have hl : left (⟨(-735 / 4096), (-367 / 2048), (-395 / 1024), (-1579 / 4096), (1049 / 2048), (2099 / 4096), (295 / 512), (1181 / 2048), (523 / 2048), (131 / 512)⟩ : Box) 3 = (⟨(-735 / 4096), (-367 / 2048), (-395 / 1024), (-1579 / 4096), (1049 / 2048), (2099 / 4096), (295 / 512), (2361 / 4096), (523 / 2048), (131 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-735 / 4096), (-367 / 2048), (-395 / 1024), (-1579 / 4096), (1049 / 2048), (2099 / 4096), (295 / 512), (1181 / 2048), (523 / 2048), (131 / 512)⟩ : Box) 3 = (⟨(-735 / 4096), (-367 / 2048), (-395 / 1024), (-1579 / 4096), (1049 / 2048), (2099 / 4096), (2361 / 4096), (1181 / 2048), (523 / 2048), (131 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-735 / 4096), (-367 / 2048), (-395 / 1024), (-1579 / 4096), (1049 / 2048), (2099 / 4096), (295 / 512), (1181 / 2048), (523 / 2048), (131 / 512)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRLRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-192 / 149) false))
            (Tree.witness (-50000000 / 38852541) false))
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
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-1638027 / 6250000) true)))))))
    (Tree.split
      (Tree.witness (-192 / 149) false)
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-192 / 149) false)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRLRRLR : Exterior false true false (⟨(-735 / 4096), (-367 / 2048), (-395 / 1024), (-1579 / 4096), (2099 / 4096), (525 / 1024), (295 / 512), (1181 / 2048), (523 / 2048), (131 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-735 / 4096), (-367 / 2048), (-395 / 1024), (-1579 / 4096), (2099 / 4096), (525 / 1024), (295 / 512), (1181 / 2048), (523 / 2048), (131 / 512)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRLRRL : Exterior false true false (⟨(-735 / 4096), (-367 / 2048), (-395 / 1024), (-1579 / 4096), (1049 / 2048), (525 / 1024), (295 / 512), (1181 / 2048), (523 / 2048), (131 / 512)⟩ : Box) := by
  have hl : left (⟨(-735 / 4096), (-367 / 2048), (-395 / 1024), (-1579 / 4096), (1049 / 2048), (525 / 1024), (295 / 512), (1181 / 2048), (523 / 2048), (131 / 512)⟩ : Box) 2 = (⟨(-735 / 4096), (-367 / 2048), (-395 / 1024), (-1579 / 4096), (1049 / 2048), (2099 / 4096), (295 / 512), (1181 / 2048), (523 / 2048), (131 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-735 / 4096), (-367 / 2048), (-395 / 1024), (-1579 / 4096), (1049 / 2048), (525 / 1024), (295 / 512), (1181 / 2048), (523 / 2048), (131 / 512)⟩ : Box) 2 = (⟨(-735 / 4096), (-367 / 2048), (-395 / 1024), (-1579 / 4096), (2099 / 4096), (525 / 1024), (295 / 512), (1181 / 2048), (523 / 2048), (131 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-735 / 4096), (-367 / 2048), (-395 / 1024), (-1579 / 4096), (1049 / 2048), (525 / 1024), (295 / 512), (1181 / 2048), (523 / 2048), (131 / 512)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRLRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.witness (25000000 / 5300587) true))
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
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (25000000 / 5300587) true)))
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
              (Tree.witness (-192 / 149) false)))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (25000000 / 5300587) true)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (15679283 / 100000000) false))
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
              (Tree.witness (5 / 32) false)))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (25000000 / 5300587) true))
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
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.witness (25000000 / 5300587) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRLRRRL : Exterior false true false (⟨(-735 / 4096), (-367 / 2048), (-1579 / 4096), (-789 / 2048), (1049 / 2048), (2099 / 4096), (295 / 512), (1181 / 2048), (523 / 2048), (131 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-735 / 4096), (-367 / 2048), (-1579 / 4096), (-789 / 2048), (1049 / 2048), (2099 / 4096), (295 / 512), (1181 / 2048), (523 / 2048), (131 / 512)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRLRRRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-60607241 / 100000000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-192 / 149) false))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-60607241 / 100000000) true)))))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRLRRRRL : Exterior false true false (⟨(-735 / 4096), (-367 / 2048), (-1579 / 4096), (-789 / 2048), (2099 / 4096), (525 / 1024), (295 / 512), (2361 / 4096), (523 / 2048), (131 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-735 / 4096), (-367 / 2048), (-1579 / 4096), (-789 / 2048), (2099 / 4096), (525 / 1024), (295 / 512), (2361 / 4096), (523 / 2048), (131 / 512)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRLRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRLRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 149) false)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-50000000 / 38852541) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-192 / 149) false))
                    (Tree.witness (-50000000 / 38852541) false)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-60607241 / 100000000) true))))))
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRLRRRRR : Exterior false true false (⟨(-735 / 4096), (-367 / 2048), (-1579 / 4096), (-789 / 2048), (2099 / 4096), (525 / 1024), (2361 / 4096), (1181 / 2048), (523 / 2048), (131 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-735 / 4096), (-367 / 2048), (-1579 / 4096), (-789 / 2048), (2099 / 4096), (525 / 1024), (2361 / 4096), (1181 / 2048), (523 / 2048), (131 / 512)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRLRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRLRRRR : Exterior false true false (⟨(-735 / 4096), (-367 / 2048), (-1579 / 4096), (-789 / 2048), (2099 / 4096), (525 / 1024), (295 / 512), (1181 / 2048), (523 / 2048), (131 / 512)⟩ : Box) := by
  have hl : left (⟨(-735 / 4096), (-367 / 2048), (-1579 / 4096), (-789 / 2048), (2099 / 4096), (525 / 1024), (295 / 512), (1181 / 2048), (523 / 2048), (131 / 512)⟩ : Box) 3 = (⟨(-735 / 4096), (-367 / 2048), (-1579 / 4096), (-789 / 2048), (2099 / 4096), (525 / 1024), (295 / 512), (2361 / 4096), (523 / 2048), (131 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-735 / 4096), (-367 / 2048), (-1579 / 4096), (-789 / 2048), (2099 / 4096), (525 / 1024), (295 / 512), (1181 / 2048), (523 / 2048), (131 / 512)⟩ : Box) 3 = (⟨(-735 / 4096), (-367 / 2048), (-1579 / 4096), (-789 / 2048), (2099 / 4096), (525 / 1024), (2361 / 4096), (1181 / 2048), (523 / 2048), (131 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-735 / 4096), (-367 / 2048), (-1579 / 4096), (-789 / 2048), (2099 / 4096), (525 / 1024), (295 / 512), (1181 / 2048), (523 / 2048), (131 / 512)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRLRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRLRRR : Exterior false true false (⟨(-735 / 4096), (-367 / 2048), (-1579 / 4096), (-789 / 2048), (1049 / 2048), (525 / 1024), (295 / 512), (1181 / 2048), (523 / 2048), (131 / 512)⟩ : Box) := by
  have hl : left (⟨(-735 / 4096), (-367 / 2048), (-1579 / 4096), (-789 / 2048), (1049 / 2048), (525 / 1024), (295 / 512), (1181 / 2048), (523 / 2048), (131 / 512)⟩ : Box) 2 = (⟨(-735 / 4096), (-367 / 2048), (-1579 / 4096), (-789 / 2048), (1049 / 2048), (2099 / 4096), (295 / 512), (1181 / 2048), (523 / 2048), (131 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-735 / 4096), (-367 / 2048), (-1579 / 4096), (-789 / 2048), (1049 / 2048), (525 / 1024), (295 / 512), (1181 / 2048), (523 / 2048), (131 / 512)⟩ : Box) 2 = (⟨(-735 / 4096), (-367 / 2048), (-1579 / 4096), (-789 / 2048), (2099 / 4096), (525 / 1024), (295 / 512), (1181 / 2048), (523 / 2048), (131 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-735 / 4096), (-367 / 2048), (-1579 / 4096), (-789 / 2048), (1049 / 2048), (525 / 1024), (295 / 512), (1181 / 2048), (523 / 2048), (131 / 512)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRLRR : Exterior false true false (⟨(-735 / 4096), (-367 / 2048), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (295 / 512), (1181 / 2048), (523 / 2048), (131 / 512)⟩ : Box) := by
  have hl : left (⟨(-735 / 4096), (-367 / 2048), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (295 / 512), (1181 / 2048), (523 / 2048), (131 / 512)⟩ : Box) 1 = (⟨(-735 / 4096), (-367 / 2048), (-395 / 1024), (-1579 / 4096), (1049 / 2048), (525 / 1024), (295 / 512), (1181 / 2048), (523 / 2048), (131 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-735 / 4096), (-367 / 2048), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (295 / 512), (1181 / 2048), (523 / 2048), (131 / 512)⟩ : Box) 1 = (⟨(-735 / 4096), (-367 / 2048), (-1579 / 4096), (-789 / 2048), (1049 / 2048), (525 / 1024), (295 / 512), (1181 / 2048), (523 / 2048), (131 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-735 / 4096), (-367 / 2048), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (295 / 512), (1181 / 2048), (523 / 2048), (131 / 512)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRLR : Exterior false true false (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (295 / 512), (1181 / 2048), (523 / 2048), (131 / 512)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (295 / 512), (1181 / 2048), (523 / 2048), (131 / 512)⟩ : Box) 0 = (⟨(-23 / 128), (-735 / 4096), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (295 / 512), (1181 / 2048), (523 / 2048), (131 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (295 / 512), (1181 / 2048), (523 / 2048), (131 / 512)⟩ : Box) 0 = (⟨(-735 / 4096), (-367 / 2048), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (295 / 512), (1181 / 2048), (523 / 2048), (131 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (295 / 512), (1181 / 2048), (523 / 2048), (131 / 512)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRL : Exterior false true false (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (295 / 512), (1181 / 2048), (261 / 1024), (131 / 512)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (295 / 512), (1181 / 2048), (261 / 1024), (131 / 512)⟩ : Box) 4 = (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (295 / 512), (1181 / 2048), (261 / 1024), (523 / 2048)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (295 / 512), (1181 / 2048), (261 / 1024), (131 / 512)⟩ : Box) 4 = (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (295 / 512), (1181 / 2048), (523 / 2048), (131 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (295 / 512), (1181 / 2048), (261 / 1024), (131 / 512)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-50000000 / 38852541) false)
    (Tree.witness (5 / 32) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRRL : Exterior false true false (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (1181 / 2048), (591 / 1024), (261 / 1024), (523 / 2048)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (1181 / 2048), (591 / 1024), (261 / 1024), (523 / 2048)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 149) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.witness (-50000000 / 38852541) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.witness (-192 / 149) false)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-50000000 / 38852541) false))))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-50000000 / 38852541) false)))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-192 / 149) false))))))
      (Tree.witness (-50000000 / 38852541) false)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRRRL : Exterior false true false (⟨(-23 / 128), (-735 / 4096), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (1181 / 2048), (591 / 1024), (523 / 2048), (131 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-735 / 4096), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (1181 / 2048), (591 / 1024), (523 / 2048), (131 / 512)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-50000000 / 38852541) false)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-192 / 149) false)))))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-50000000 / 38852541) false)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRRRRL : Exterior false true false (⟨(-735 / 4096), (-367 / 2048), (-395 / 1024), (-1579 / 4096), (1049 / 2048), (525 / 1024), (1181 / 2048), (591 / 1024), (523 / 2048), (131 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-735 / 4096), (-367 / 2048), (-395 / 1024), (-1579 / 4096), (1049 / 2048), (525 / 1024), (1181 / 2048), (591 / 1024), (523 / 2048), (131 / 512)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-192 / 149) false))
          (Tree.split
            (Tree.witness (5 / 32) false)
            (Tree.witness (-192 / 149) false)))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (5 / 32) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-1638027 / 6250000) true)))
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
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRRRRRL : Exterior false true false (⟨(-735 / 4096), (-367 / 2048), (-1579 / 4096), (-789 / 2048), (1049 / 2048), (2099 / 4096), (1181 / 2048), (591 / 1024), (523 / 2048), (131 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-735 / 4096), (-367 / 2048), (-1579 / 4096), (-789 / 2048), (1049 / 2048), (2099 / 4096), (1181 / 2048), (591 / 1024), (523 / 2048), (131 / 512)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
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
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (-192 / 149) false))
            (Tree.witness (-50000000 / 38852541) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.witness (5 / 32) false))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-192 / 149) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (25000000 / 5300587) true))))
              (Tree.split
                (Tree.witness (5 / 32) false)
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
                        (Tree.witness (15679283 / 100000000) false)))))))
            (Tree.witness (-192 / 149) false)))))
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.witness (-192 / 149) false)
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.split
            (Tree.witness (5 / 32) false)
            (Tree.witness (-50000000 / 38852541) false))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRRRRRR : Exterior false true false (⟨(-735 / 4096), (-367 / 2048), (-1579 / 4096), (-789 / 2048), (2099 / 4096), (525 / 1024), (1181 / 2048), (591 / 1024), (523 / 2048), (131 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-735 / 4096), (-367 / 2048), (-1579 / 4096), (-789 / 2048), (2099 / 4096), (525 / 1024), (1181 / 2048), (591 / 1024), (523 / 2048), (131 / 512)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRRRRR : Exterior false true false (⟨(-735 / 4096), (-367 / 2048), (-1579 / 4096), (-789 / 2048), (1049 / 2048), (525 / 1024), (1181 / 2048), (591 / 1024), (523 / 2048), (131 / 512)⟩ : Box) := by
  have hl : left (⟨(-735 / 4096), (-367 / 2048), (-1579 / 4096), (-789 / 2048), (1049 / 2048), (525 / 1024), (1181 / 2048), (591 / 1024), (523 / 2048), (131 / 512)⟩ : Box) 2 = (⟨(-735 / 4096), (-367 / 2048), (-1579 / 4096), (-789 / 2048), (1049 / 2048), (2099 / 4096), (1181 / 2048), (591 / 1024), (523 / 2048), (131 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-735 / 4096), (-367 / 2048), (-1579 / 4096), (-789 / 2048), (1049 / 2048), (525 / 1024), (1181 / 2048), (591 / 1024), (523 / 2048), (131 / 512)⟩ : Box) 2 = (⟨(-735 / 4096), (-367 / 2048), (-1579 / 4096), (-789 / 2048), (2099 / 4096), (525 / 1024), (1181 / 2048), (591 / 1024), (523 / 2048), (131 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-735 / 4096), (-367 / 2048), (-1579 / 4096), (-789 / 2048), (1049 / 2048), (525 / 1024), (1181 / 2048), (591 / 1024), (523 / 2048), (131 / 512)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRRRR : Exterior false true false (⟨(-735 / 4096), (-367 / 2048), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (1181 / 2048), (591 / 1024), (523 / 2048), (131 / 512)⟩ : Box) := by
  have hl : left (⟨(-735 / 4096), (-367 / 2048), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (1181 / 2048), (591 / 1024), (523 / 2048), (131 / 512)⟩ : Box) 1 = (⟨(-735 / 4096), (-367 / 2048), (-395 / 1024), (-1579 / 4096), (1049 / 2048), (525 / 1024), (1181 / 2048), (591 / 1024), (523 / 2048), (131 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-735 / 4096), (-367 / 2048), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (1181 / 2048), (591 / 1024), (523 / 2048), (131 / 512)⟩ : Box) 1 = (⟨(-735 / 4096), (-367 / 2048), (-1579 / 4096), (-789 / 2048), (1049 / 2048), (525 / 1024), (1181 / 2048), (591 / 1024), (523 / 2048), (131 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-735 / 4096), (-367 / 2048), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (1181 / 2048), (591 / 1024), (523 / 2048), (131 / 512)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRRR : Exterior false true false (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (1181 / 2048), (591 / 1024), (523 / 2048), (131 / 512)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (1181 / 2048), (591 / 1024), (523 / 2048), (131 / 512)⟩ : Box) 0 = (⟨(-23 / 128), (-735 / 4096), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (1181 / 2048), (591 / 1024), (523 / 2048), (131 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (1181 / 2048), (591 / 1024), (523 / 2048), (131 / 512)⟩ : Box) 0 = (⟨(-735 / 4096), (-367 / 2048), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (1181 / 2048), (591 / 1024), (523 / 2048), (131 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (1181 / 2048), (591 / 1024), (523 / 2048), (131 / 512)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRR : Exterior false true false (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (1181 / 2048), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (1181 / 2048), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) 4 = (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (1181 / 2048), (591 / 1024), (261 / 1024), (523 / 2048)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (1181 / 2048), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) 4 = (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (1181 / 2048), (591 / 1024), (523 / 2048), (131 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (1181 / 2048), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLR : Exterior false true false (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) 3 = (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (295 / 512), (1181 / 2048), (261 / 1024), (131 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) 3 = (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (1181 / 2048), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLL : Exterior false true false (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-789 / 2048), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-789 / 2048), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) 2 = (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-789 / 2048), (131 / 256), (1049 / 2048), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-789 / 2048), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) 2 = (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-789 / 2048), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLRLTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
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
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLRL : Exterior false true false (⟨(-23 / 128), (-367 / 2048), (-789 / 2048), (-197 / 512), (131 / 256), (1049 / 2048), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-367 / 2048), (-789 / 2048), (-197 / 512), (131 / 256), (1049 / 2048), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 149) false)
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-192 / 149) false)))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.witness (25000000 / 5300587) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (15679283 / 100000000) false))))
            (Tree.split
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
                    (Tree.witness (25000000 / 5300587) true))))
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.split
                            (Tree.witness (25000000 / 5300587) true)
                            (Tree.witness (15679283 / 100000000) false)))
                        (Tree.witness (15679283 / 100000000) false))
                      (Tree.witness (-50000000 / 38852541) false))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.witness (15679283 / 100000000) false))
                      (Tree.witness (-60607241 / 100000000) true)))))))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (25000000 / 5300587) true))))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLRR : Exterior false true false (⟨(-23 / 128), (-367 / 2048), (-789 / 2048), (-197 / 512), (1049 / 2048), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-367 / 2048), (-789 / 2048), (-197 / 512), (1049 / 2048), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLR : Exterior false true false (⟨(-23 / 128), (-367 / 2048), (-789 / 2048), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-367 / 2048), (-789 / 2048), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) 2 = (⟨(-23 / 128), (-367 / 2048), (-789 / 2048), (-197 / 512), (131 / 256), (1049 / 2048), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-367 / 2048), (-789 / 2048), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) 2 = (⟨(-23 / 128), (-367 / 2048), (-789 / 2048), (-197 / 512), (1049 / 2048), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-367 / 2048), (-789 / 2048), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRL : Exterior false true false (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) 1 = (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-789 / 2048), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) 1 = (⟨(-23 / 128), (-367 / 2048), (-789 / 2048), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRLR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRL_checked : Exterior false true false (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRL
private def cover7LLRLRRRRLRRRLLLRLRLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-67 / 192) true)
    (Tree.split
      (Tree.witness (192 / 125) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (48 / 31) false)
            (Tree.split
              (Tree.witness (-1 / 3) true)
              (Tree.witness (192 / 49) true)))
          (Tree.witness (-17 / 48) true))
        (Tree.split
          (Tree.split
            (Tree.witness (3 / 2) false)
            (Tree.split
              (Tree.witness (-1 / 3) true)
              (Tree.witness (96 / 65) false)))
          (Tree.witness (-67 / 192) true)))))

private theorem cover7LLRLRRRRLRRRLLLRLRLRL : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 1 cover7LLRLRRRRLRRRLLLRLRLRLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRLLLRLRLRRLTree : Tree :=
  (Tree.witness (-11 / 32) true)

private theorem cover7LLRLRRRRLRRRLLLRLRLRRL : Exterior false false false (⟨(-1 / 16), (0), (-1 / 4), (-3 / 16), (5 / 8), (3 / 4), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 16), (0), (-1 / 4), (-3 / 16), (5 / 8), (3 / 4), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 2 cover7LLRLRRRRLRRRLLLRLRLRRLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRLLLRLRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 125) false)
        (Tree.split
          (Tree.witness (-21 / 64) true)
          (Tree.witness (192 / 49) true)))
      (Tree.witness (-67 / 192) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-65 / 192) true)
          (Tree.witness (96 / 25) true))
        (Tree.witness (17 / 192) false))
      (Tree.witness (-11 / 32) true)))

private theorem cover7LLRLRRRRLRRRLLLRLRLRRRL : Exterior false false false (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (5 / 8), (11 / 16), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (5 / 8), (11 / 16), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 3 cover7LLRLRRRRLRRRLLLRLRLRRRLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRLLLRLRLRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-31 / 96) true)
        (Tree.split
          (Tree.witness (192 / 49) true)
          (Tree.split
            (Tree.witness (96 / 25) true)
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 25) true)
                (Tree.witness (-139 / 192) true))
              (Tree.witness (96 / 25) true)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-21 / 64) true)
                (Tree.witness (17 / 192) false))
              (Tree.witness (-17 / 48) true))
            (Tree.witness (-61 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-65 / 192) true)
                  (Tree.witness (-139 / 192) true))
                (Tree.witness (-35 / 48) true))
              (Tree.witness (-67 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-65 / 192) true)
                  (Tree.witness (-139 / 192) true))
                (Tree.witness (-139 / 192) true))
              (Tree.witness (-11 / 32) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 25) true)
            (Tree.split
              (Tree.witness (-17 / 24) true)
              (Tree.witness (96 / 25) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-71 / 96) true)
              (Tree.witness (48 / 13) true))
            (Tree.split
              (Tree.witness (-71 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1 / 3) true)
                  (Tree.witness (-35 / 48) true))
                (Tree.witness (-47 / 64) true)))))))
    (Tree.witness (-11 / 32) true))

private theorem cover7LLRLRRRRLRRRLLLRLRLRRRRL : Exterior false false false (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-1), (-15 / 16), (5 / 8), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-1), (-15 / 16), (5 / 8), (3 / 4)⟩ : Box) 4 cover7LLRLRRRRLRRRLLLRLRLRRRRLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRLLLRLRLRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-21 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 17) true)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 127) false)
                (Tree.witness (17 / 192) false))
              (Tree.witness (-21 / 64) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-5 / 16) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-47 / 64) true)
                        (Tree.witness (-21 / 64) true))
                      (Tree.split
                        (Tree.witness (-35 / 48) true)
                        (Tree.witness (-21 / 64) true))))
                  (Tree.witness (96 / 25) true))
                (Tree.witness (-23 / 32) true))
              (Tree.witness (3 / 2) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-5 / 16) true)
                  (Tree.split
                    (Tree.witness (96 / 25) true)
                    (Tree.witness (-47 / 64) true)))
                (Tree.witness (3 / 32) false))
              (Tree.witness (-5 / 16) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-31 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 12) false)
              (Tree.witness (-11 / 32) true))
            (Tree.witness (1 / 12) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 12) false)
              (Tree.witness (64 / 43) false))
            (Tree.witness (1 / 12) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-143 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1 / 3) true)
                  (Tree.witness (-35 / 48) true))
                (Tree.witness (-35 / 48) true)))
            (Tree.witness (3 / 32) false)))))
    (Tree.witness (-65 / 192) true))

private theorem cover7LLRLRRRRLRRRLLLRLRLRRRRR : Exterior false false false (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-15 / 16), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-15 / 16), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 4 cover7LLRLRRRRLRRRLLLRLRLRRRRRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRLLLRLRLRRRR : Exterior false false false (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 3 = (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-1), (-15 / 16), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 3 = (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-15 / 16), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 3 (hl.symm ▸ cover7LLRLRRRRLRRRLLLRLRLRRRRL) (hr.symm ▸ cover7LLRLRRRRLRRRLLLRLRLRRRRR)


private theorem cover7LLRLRRRRLRRRLLLRLRLRRR : Exterior false false false (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 2 = (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (5 / 8), (11 / 16), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 2 = (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 2 (hl.symm ▸ cover7LLRLRRRRLRRRLLLRLRLRRRL) (hr.symm ▸ cover7LLRLRRRRLRRRLLLRLRLRRRR)


private theorem cover7LLRLRRRRLRRRLLLRLRLRR : Exterior false false false (⟨(-1 / 16), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 16), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 1 = (⟨(-1 / 16), (0), (-1 / 4), (-3 / 16), (5 / 8), (3 / 4), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 16), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 1 = (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 16), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 1 (hl.symm ▸ cover7LLRLRRRRLRRRLLLRLRLRRL) (hr.symm ▸ cover7LLRLRRRRLRRRLLLRLRLRRR)


private theorem cover7LLRLRRRRLRRRLLLRLRLR : Exterior false false false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 0 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 0 = (⟨(-1 / 16), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 0 (hl.symm ▸ cover7LLRLRRRRLRRRLLLRLRLRL) (hr.symm ▸ cover7LLRLRRRRLRRRLLLRLRLRR)

public theorem cover7LLRLRRRRLRRRLLLRLRLR_checked : Exterior false false false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) := cover7LLRLRRRRLRRRLLLRLRLR
private def cover7RLRLRLRRLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-59 / 192) true)
          (Tree.split
            (Tree.witness (17 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 12) false)
                (Tree.witness (-65 / 192) true))
              (Tree.witness (5 / 64) false))))
        (Tree.witness (7 / 96) false))
      (Tree.witness (-11 / 32) true))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.witness (-67 / 192) true)))

private theorem cover7RLRLRLRRLRLLL : Exterior false false false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound false false false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 3 cover7RLRLRLRRLRLLLTree (by decide +kernel)

private def cover7RLRLRLRRLRLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-3) true)
            (Tree.witness (-71 / 192) true))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.witness (-3) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (19 / 192) false)
            (Tree.split
              (Tree.witness (-11 / 32) true)
              (Tree.split
                (Tree.witness (-67 / 192) true)
                (Tree.witness (17 / 192) false))))
          (Tree.witness (19 / 192) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-3) true)
                (Tree.witness (-47 / 64) true))
              (Tree.witness (-35 / 48) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-17 / 48) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-11 / 32) true)
                        (Tree.witness (-137 / 192) true))
                      (Tree.witness (-13 / 32) true))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-65 / 192) true)
                        (Tree.witness (-67 / 96) true))
                      (Tree.witness (-37 / 96) true)))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-139 / 192) true)
                      (Tree.witness (-13 / 32) true))
                    (Tree.split
                      (Tree.witness (-23 / 32) true)
                      (Tree.witness (-3 / 8) true)))))
              (Tree.split
                (Tree.witness (-192 / 61) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-71 / 96) true)
                      (Tree.witness (-73 / 192) true))
                    (Tree.witness (1 / 12) false))
                  (Tree.witness (-35 / 48) true)))))
          (Tree.split
            (Tree.witness (17 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-67 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (17 / 192) false)
                      (Tree.witness (-3 / 8) true))
                    (Tree.witness (-31 / 96) true))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-16 / 5) true)
                        (Tree.witness (-143 / 192) true))
                      (Tree.witness (-35 / 96) true))
                    (Tree.split
                      (Tree.witness (5 / 64) false)
                      (Tree.witness (-23 / 64) true)))))
              (Tree.witness (1 / 12) false))))))
    (Tree.split
      (Tree.split
        (Tree.witness (1 / 12) false)
        (Tree.witness (-3) true))
      (Tree.witness (5 / 64) false)))

private theorem cover7RLRLRLRRLRLLRLL : Exterior false false false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 0 cover7RLRLRLRRLRLLRLLTree (by decide +kernel)

private def cover7RLRLRLRRLRLLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-73 / 192) true)
    (Tree.split
      (Tree.witness (-35 / 96) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-37 / 96) true)
              (Tree.witness (11 / 192) false))
            (Tree.witness (-27 / 64) true))
          (Tree.split
            (Tree.witness (1 / 16) false)
            (Tree.witness (-19 / 48) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 32) true)
                (Tree.split
                  (Tree.witness (-37 / 96) true)
                  (Tree.split
                    (Tree.witness (-43 / 64) true)
                    (Tree.split
                      (Tree.witness (-47 / 64) true)
                      (Tree.witness (-43 / 96) true)))))
              (Tree.witness (5 / 64) false))
            (Tree.witness (-43 / 96) true))
          (Tree.split
            (Tree.witness (5 / 64) false)
            (Tree.witness (-77 / 192) true))))))

private theorem cover7RLRLRLRRLRLLRLR : Exterior false false false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) :=
  check_sound false false false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 0 cover7RLRLRLRRLRLLRLRTree (by decide +kernel)


private theorem cover7RLRLRLRRLRLLRL : Exterior false false false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (-1), (-3 / 4), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (-1), (-3 / 4), (1 / 2), (1)⟩ : Box) 4 = (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (-1), (-3 / 4), (1 / 2), (1)⟩ : Box) 4 = (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (-1), (-3 / 4), (1 / 2), (1)⟩ : Box) 4 (hl.symm ▸ cover7RLRLRLRRLRLLRLL) (hr.symm ▸ cover7RLRLRLRRLRLLRLR)

private def cover7RLRLRLRRLRLLRRTree : Tree :=
  (Tree.split
    (Tree.witness (19 / 192) false)
    (Tree.split
      (Tree.witness (-71 / 192) true)
      (Tree.split
        (Tree.witness (-23 / 64) true)
        (Tree.witness (13 / 192) false))))

private theorem cover7RLRLRLRRLRLLRR : Exterior false false false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (-3 / 4), (-1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound false false false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (-3 / 4), (-1 / 2), (1 / 2), (1)⟩ : Box) 4 cover7RLRLRLRRLRLLRRTree (by decide +kernel)


private theorem cover7RLRLRLRRLRLLR : Exterior false false false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 3 = (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (-1), (-3 / 4), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 3 = (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (-3 / 4), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 3 (hl.symm ▸ cover7RLRLRLRRLRLLRL) (hr.symm ▸ cover7RLRLRLRRLRLLRR)


private theorem cover7RLRLRLRRLRLL : Exterior false false false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 2 = (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 2 = (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 2 (hl.symm ▸ cover7RLRLRLRRLRLLL) (hr.symm ▸ cover7RLRLRLRRLRLLR)

public theorem cover7RLRLRLRRLRLL_checked : Exterior false false false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := cover7RLRLRLRRLRLL

end CFM.Six.PhaseCover
