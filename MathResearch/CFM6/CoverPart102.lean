module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover4LRLLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (64) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96) true)
              (Tree.witness (96) true))
            (Tree.witness (24) true))
          (Tree.witness (192 / 103) false)))
      (Tree.split
        (Tree.witness (32) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 5) true)
                (Tree.split
                  (Tree.witness (96) true)
                  (Tree.witness (9 / 16) false)))
              (Tree.split
                (Tree.witness (48) true)
                (Tree.split
                  (Tree.witness (96) true)
                  (Tree.split
                    (Tree.witness (53 / 96) false)
                    (Tree.witness (-192 / 179) true)))))
            (Tree.split
              (Tree.witness (107 / 192) false)
              (Tree.split
                (Tree.witness (24) true)
                (Tree.witness (13 / 24) false))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 3) true)
                (Tree.split
                  (Tree.witness (192 / 7) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-64 / 63) true)
                      (Tree.witness (109 / 192) false))
                    (Tree.witness (16) true))))
              (Tree.split
                (Tree.witness (64 / 37) false)
                (Tree.split
                  (Tree.witness (64 / 3) true)
                  (Tree.witness (-12 / 11) true))))
            (Tree.witness (96 / 5) true)))))
    (Tree.split
      (Tree.witness (32) true)
      (Tree.split
        (Tree.witness (96) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-16 / 7) false)
            (Tree.split
              (Tree.split
                (Tree.witness (48) true)
                (Tree.split
                  (Tree.witness (96) true)
                  (Tree.split
                    (Tree.witness (17 / 32) false)
                    (Tree.witness (64 / 3) true))))
              (Tree.witness (-192 / 5) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-96) true)
                  (Tree.witness (-64 / 57) true))
                (Tree.witness (-96 / 41) false))
              (Tree.witness (-50000000 / 18699419) false))
            (Tree.witness (64 / 3) true))))))

private theorem cover4LRLLLLLLL : Exterior false true true (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) :=
  check_sound false true true (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 cover4LRLLLLLLLTree (by decide +kernel)

private def cover4LRLLLLLLRTree : Tree :=
  (Tree.split
    (Tree.witness (64 / 33) false)
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 107) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 101) false)
              (Tree.witness (96) true))
            (Tree.witness (64 / 35) false))
          (Tree.witness (12 / 7) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 101) false)
              (Tree.witness (-64) true))
            (Tree.witness (15 / 32) false))
          (Tree.witness (96 / 59) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 107) false)
                (Tree.witness (31 / 64) false))
              (Tree.split
                (Tree.witness (32) true)
                (Tree.split
                  (Tree.witness (96) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192) true)
                      (Tree.witness (11 / 24) false))
                    (Tree.split
                      (Tree.witness (192) true)
                      (Tree.witness (23 / 48) false))))))
            (Tree.witness (91 / 192) false))
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 5) true)
              (Tree.witness (192 / 11) true))
            (Tree.witness (96 / 55) false))))))

private theorem cover4LRLLLLLLR : Exterior false true true (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) :=
  check_sound false true true (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 cover4LRLLLLLLRTree (by decide +kernel)


private theorem cover4LRLLLLLL : Exterior false true true (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover4LRLLLLLLL) (hr.symm ▸ cover4LRLLLLLLR)

private def cover4LRLLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (12 / 7) false)
      (Tree.split
        (Tree.witness (48 / 31) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-67 / 192) true)
                (Tree.witness (-48) true))
              (Tree.split
                (Tree.witness (24 / 13) false)
                (Tree.witness (64) true)))
            (Tree.witness (-37 / 96) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 127) false)
                (Tree.split
                  (Tree.witness (16 / 11) false)
                  (Tree.witness (-50000000 / 18699419) false)))
              (Tree.split
                (Tree.witness (192 / 113) false)
                (Tree.split
                  (Tree.witness (64 / 41) false)
                  (Tree.split
                    (Tree.witness (192 / 7) true)
                    (Tree.split
                      (Tree.witness (32) true)
                      (Tree.witness (32 / 21) false))))))
            (Tree.witness (192 / 127) false)))))
    (Tree.witness (64 / 39) false))

private theorem cover4LRLLLLLR : Exterior false true true (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false true true (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 cover4LRLLLLLRTree (by decide +kernel)


private theorem cover4LRLLLLL : Exterior false true true (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover4LRLLLLLL) (hr.symm ▸ cover4LRLLLLLR)

private def cover4LRLLLLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 61) true)
          (Tree.split
            (Tree.witness (107 / 192) false)
            (Tree.split
              (Tree.witness (192 / 107) false)
              (Tree.witness (35 / 64) false))))
        (Tree.split
          (Tree.witness (-192 / 179) true)
          (Tree.witness (64 / 35) false)))
      (Tree.split
        (Tree.witness (9 / 16) false)
        (Tree.split
          (Tree.witness (-32 / 31) true)
          (Tree.split
            (Tree.witness (9 / 16) false)
            (Tree.witness (-12 / 11) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 185) true)
          (Tree.witness (103 / 192) false))
        (Tree.split
          (Tree.witness (-192 / 181) true)
          (Tree.split
            (Tree.witness (37 / 64) false)
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 35) false)
                (Tree.witness (37 / 64) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (17 / 32) false)
                  (Tree.witness (96 / 55) false))
                (Tree.witness (103 / 192) false))))))
      (Tree.split
        (Tree.witness (17 / 32) false)
        (Tree.split
          (Tree.witness (-192 / 187) true)
          (Tree.witness (13 / 24) false)))))

private theorem cover4LRLLLLRLLL : Exterior false true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 0 cover4LRLLLLRLLLTree (by decide +kernel)

private def cover4LRLLLLRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-32 / 27) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 83) true)
                  (Tree.witness (192 / 109) false))
                (Tree.witness (192 / 113) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-32 / 29) true)
                  (Tree.witness (101 / 192) false))
                (Tree.witness (-8 / 7) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (103 / 192) false)
                    (Tree.witness (-64 / 55) true))
                  (Tree.witness (101 / 192) false))
                (Tree.split
                  (Tree.witness (-96 / 85) true)
                  (Tree.witness (64 / 37) false)))
              (Tree.split
                (Tree.witness (17 / 32) false)
                (Tree.witness (-8 / 7) true))))
          (Tree.witness (96) true)))
      (Tree.split
        (Tree.witness (-8 / 7) true)
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 115) false)
            (Tree.split
              (Tree.witness (32 / 19) false)
              (Tree.witness (-96 / 85) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (192) true)
              (Tree.witness (-50000000 / 38852541) true))
            (Tree.split
              (Tree.witness (192) true)
              (Tree.witness (-50000000 / 38852541) true))))))
    (Tree.witness (-6 / 5) true))

private theorem cover4LRLLLLRLLRL : Exterior false true true (⟨(-1), (-3 / 4), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true true (⟨(-1), (-3 / 4), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 1 cover4LRLLLLRLLRLTree (by decide +kernel)

private def cover4LRLLLLRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 161) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (103 / 192) false)
                (Tree.split
                  (Tree.witness (-96 / 85) true)
                  (Tree.witness (101 / 192) false)))
              (Tree.witness (17 / 32) false))
            (Tree.witness (103 / 192) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 77) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) false)
                  (Tree.split
                    (Tree.witness (1 / 2) false)
                    (Tree.witness (-50000000 / 18699419) false)))
                (Tree.witness (-192 / 155) true)))
            (Tree.witness (-50000000 / 18699419) false))))
      (Tree.split
        (Tree.witness (-8 / 7) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-48 / 43) true)
                  (Tree.witness (32 / 19) false))
                (Tree.witness (64 / 39) false))
              (Tree.witness (-96 / 85) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 173) true)
                  (Tree.split
                    (Tree.witness (49 / 96) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (32) true)
                        (Tree.witness (49 / 96) false))
                      (Tree.witness (-50000000 / 18699419) false))))
                (Tree.split
                  (Tree.witness (-48 / 43) true)
                  (Tree.witness (192 / 119) false)))
              (Tree.witness (-64 / 57) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (48) true)
              (Tree.witness (-50000000 / 38852541) true))
            (Tree.witness (-50000000 / 18699419) false)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 173) true)
        (Tree.split
          (Tree.witness (97 / 192) false)
          (Tree.witness (-64 / 53) true)))
      (Tree.witness (-64 / 55) true)))

private theorem cover4LRLLLLRLLRR : Exterior false true true (⟨(-3 / 4), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true true (⟨(-3 / 4), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 1 cover4LRLLLLRLLRRTree (by decide +kernel)


private theorem cover4LRLLLLRLLR : Exterior false true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 0 = (⟨(-1), (-3 / 4), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 0 = (⟨(-3 / 4), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 0 (hl.symm ▸ cover4LRLLLLRLLRL) (hr.symm ▸ cover4LRLLLLRLLRR)


private theorem cover4LRLLLLRLL : Exterior false true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover4LRLLLLRLLL) (hr.symm ▸ cover4LRLLLLRLLR)

private def cover4LRLLLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (64 / 33) false)
      (Tree.witness (103 / 192) false))
    (Tree.witness (13 / 24) false))

private theorem cover4LRLLLLRLRL : Exterior false true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 cover4LRLLLLRLRLTree (by decide +kernel)

private def cover4LRLLLLRLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (16 / 9) false)
          (Tree.witness (33 / 64) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-64) true)
                (Tree.witness (15679283 / 100000000) true))
              (Tree.witness (192 / 119) false))
            (Tree.split
              (Tree.witness (15679283 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 19) false)
                  (Tree.witness (-48) true))
                (Tree.witness (15679283 / 100000000) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192) true)
                (Tree.split
                  (Tree.witness (23 / 48) false)
                  (Tree.witness (-64) true)))
              (Tree.split
                (Tree.witness (192) true)
                (Tree.witness (192 / 115) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (47 / 96) false)
                  (Tree.witness (-192 / 5) true))
                (Tree.witness (15679283 / 100000000) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (101 / 192) false)
                  (Tree.witness (-64) true))
                (Tree.witness (192 / 127) false))))))
      (Tree.witness (64 / 39) false))
    (Tree.split
      (Tree.split
        (Tree.witness (96 / 53) false)
        (Tree.split
          (Tree.witness (8 / 5) false)
          (Tree.split
            (Tree.witness (192 / 119) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 115) false)
                  (Tree.witness (192) true))
                (Tree.witness (48 / 29) false))
              (Tree.witness (8 / 5) false)))))
      (Tree.witness (192 / 109) false)))

private theorem cover4LRLLLLRLRRLL : Exterior false true true (⟨(-1), (-3 / 4), (1 / 2), (3 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true true (⟨(-1), (-3 / 4), (1 / 2), (3 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 cover4LRLLLLRLRRLLTree (by decide +kernel)

private def cover4LRLLLLRLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (95 / 192) false)
        (Tree.split
          (Tree.witness (15679283 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (47 / 96) false)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) true)
                    (Tree.witness (25 / 48) false)))
                (Tree.witness (15679283 / 100000000) true)))
            (Tree.witness (15679283 / 100000000) true))))
      (Tree.witness (15679283 / 100000000) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 37) false)
          (Tree.split
            (Tree.witness (64 / 37) false)
            (Tree.witness (1 / 2) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.witness (15679283 / 100000000) true))
              (Tree.witness (8 / 5) false))
            (Tree.split
              (Tree.witness (15679283 / 100000000) true)
              (Tree.witness (-50000000 / 38852541) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.witness (192 / 125) false))
              (Tree.witness (96 / 65) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.witness (15679283 / 100000000) true))
              (Tree.witness (-50000000 / 38852541) true)))))
      (Tree.witness (96 / 59) false)))

private theorem cover4LRLLLLRLRRLR : Exterior false true true (⟨(-1), (-3 / 4), (3 / 4), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true true (⟨(-1), (-3 / 4), (3 / 4), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 cover4LRLLLLRLRRLRTree (by decide +kernel)


private theorem cover4LRLLLLRLRRL : Exterior false true true (⟨(-1), (-3 / 4), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-3 / 4), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 = (⟨(-1), (-3 / 4), (1 / 2), (3 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-3 / 4), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 = (⟨(-1), (-3 / 4), (3 / 4), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1), (-3 / 4), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 (hl.symm ▸ cover4LRLLLLRLRRLL) (hr.symm ▸ cover4LRLLLLRLRRLR)

private def cover4LRLLLLRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (47 / 96) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (31 / 64) false)
                  (Tree.witness (-192 / 7) true))
                (Tree.witness (91 / 192) false))
              (Tree.split
                (Tree.witness (48) true)
                (Tree.split
                  (Tree.witness (15 / 32) false)
                  (Tree.witness (96) true))))
            (Tree.split
              (Tree.witness (95 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (31 / 64) false)
                  (Tree.witness (192) true))
                (Tree.witness (91 / 192) false))))
          (Tree.split
            (Tree.split
              (Tree.witness (31 / 64) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (23 / 48) false)
                  (Tree.witness (-50000000 / 18699419) false))
                (Tree.witness (11 / 24) false)))
            (Tree.witness (31 / 64) false))))
      (Tree.witness (11 / 24) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (12 / 7) false)
          (Tree.split
            (Tree.witness (32 / 19) false)
            (Tree.witness (1 / 2) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (32) true)
                (Tree.witness (64 / 39) false))
              (Tree.witness (192 / 13) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 119) false)
                    (Tree.witness (1 / 2) false))
                  (Tree.witness (64) true))
                (Tree.split
                  (Tree.witness (91 / 192) false)
                  (Tree.split
                    (Tree.witness (8 / 5) false)
                    (Tree.witness (47 / 96) false))))
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 157) true)
                  (Tree.witness (-50000000 / 38852541) true))
                (Tree.witness (96 / 59) false))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (24) true)
                    (Tree.witness (-50000000 / 18699419) false))
                  (Tree.witness (-50000000 / 18699419) false))
                (Tree.split
                  (Tree.witness (89 / 192) false)
                  (Tree.witness (24) true)))
              (Tree.witness (12) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (23 / 48) false)
                  (Tree.witness (-50000000 / 18699419) false))
                (Tree.witness (89 / 192) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 157) true)
                  (Tree.witness (-50000000 / 18699419) false))
                (Tree.split
                  (Tree.witness (91 / 192) false)
                  (Tree.split
                    (Tree.witness (96 / 61) false)
                    (Tree.split
                      (Tree.witness (48 / 31) false)
                      (Tree.witness (15 / 32) false)))))))))
      (Tree.witness (64 / 41) false)))

private theorem cover4LRLLLLRLRRRL : Exterior false true true (⟨(-3 / 4), (-1 / 2), (1 / 2), (3 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true true (⟨(-3 / 4), (-1 / 2), (1 / 2), (3 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 cover4LRLLLLRLRRRLTree (by decide +kernel)

private def cover4LRLLLLRLRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (47 / 96) false)
    (Tree.split
      (Tree.split
        (Tree.witness (1 / 2) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 157) true)
                (Tree.witness (91 / 192) false))
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.witness (192 / 125) false)))
            (Tree.split
              (Tree.witness (47 / 96) false)
              (Tree.witness (-192 / 155) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (31 / 64) false)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.witness (91 / 192) false)))
            (Tree.witness (97 / 192) false))))
      (Tree.witness (89 / 192) false)))

private theorem cover4LRLLLLRLRRRR : Exterior false true true (⟨(-3 / 4), (-1 / 2), (3 / 4), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true true (⟨(-3 / 4), (-1 / 2), (3 / 4), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 cover4LRLLLLRLRRRRTree (by decide +kernel)


private theorem cover4LRLLLLRLRRR : Exterior false true true (⟨(-3 / 4), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-3 / 4), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 = (⟨(-3 / 4), (-1 / 2), (1 / 2), (3 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 4), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 = (⟨(-3 / 4), (-1 / 2), (3 / 4), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-3 / 4), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 (hl.symm ▸ cover4LRLLLLRLRRRL) (hr.symm ▸ cover4LRLLLLRLRRRR)


private theorem cover4LRLLLLRLRR : Exterior false true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 = (⟨(-1), (-3 / 4), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 = (⟨(-3 / 4), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 (hl.symm ▸ cover4LRLLLLRLRRL) (hr.symm ▸ cover4LRLLLLRLRRR)


private theorem cover4LRLLLLRLR : Exterior false true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover4LRLLLLRLRL) (hr.symm ▸ cover4LRLLLLRLRR)


private theorem cover4LRLLLLRL : Exterior false true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover4LRLLLLRLL) (hr.symm ▸ cover4LRLLLLRLR)

private def cover4LRLLLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (64 / 37) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 89) true)
            (Tree.witness (96 / 55) false))
          (Tree.witness (64 / 39) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (16 / 9) false)
                (Tree.split
                  (Tree.witness (48 / 5) true)
                  (Tree.witness (-12 / 11) true)))
              (Tree.witness (-48 / 43) true))
            (Tree.witness (32 / 19) false))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 31) true)
              (Tree.witness (8 / 5) false))
            (Tree.witness (192 / 113) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 179) true)
            (Tree.split
              (Tree.witness (29 / 48) false)
              (Tree.split
                (Tree.witness (-32 / 27) true)
                (Tree.witness (-64 / 55) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 119) false)
                  (Tree.split
                    (Tree.witness (-192 / 173) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.split
                  (Tree.witness (-9 / 32) true)
                  (Tree.split
                    (Tree.witness (41 / 64) false)
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.witness (-64 / 55) true))
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (48 / 29) false)
                (Tree.split
                  (Tree.witness (64 / 39) false)
                  (Tree.split
                    (Tree.witness (-64 / 53) true)
                    (Tree.witness (64 / 41) false)))))))))
    (Tree.split
      (Tree.split
        (Tree.witness (64 / 45) false)
        (Tree.witness (-50000000 / 38852541) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 55) true)
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 59) false)
                (Tree.split
                  (Tree.witness (192 / 121) false)
                  (Tree.witness (-96 / 83) true)))
              (Tree.witness (-50000000 / 38852541) true)))
          (Tree.witness (64 / 45) false))
        (Tree.split
          (Tree.witness (-50000000 / 38852541) true)
          (Tree.split
            (Tree.witness (-50000000 / 38852541) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 77) true)
                (Tree.witness (-96 / 77) true))
              (Tree.witness (-50000000 / 38852541) true)))))))

private theorem cover4LRLLLLRRL : Exterior false true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) :=
  check_sound false true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 cover4LRLLLLRRLTree (by decide +kernel)

private def cover4LRLLLLRRRTree : Tree :=
  (Tree.split
    (Tree.witness (12 / 7) false)
    (Tree.split
      (Tree.witness (32 / 21) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (12 / 7) false)
              (Tree.split
                (Tree.witness (192 / 121) false)
                (Tree.split
                  (Tree.witness (48 / 31) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-50000000 / 38852541) true)
                      (Tree.witness (8 / 5) false))
                    (Tree.witness (48 / 31) false)))))
            (Tree.witness (192 / 113) false))
          (Tree.witness (192 / 121) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 115) false)
                (Tree.split
                  (Tree.witness (96 / 59) false)
                  (Tree.split
                    (Tree.witness (47 / 96) false)
                    (Tree.witness (192 / 119) false))))
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 43) false)
                  (Tree.witness (-50000000 / 38852541) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-50000000 / 38852541) true)
                      (Tree.witness (3 / 2) false))
                    (Tree.witness (-192 / 151) true))
                  (Tree.witness (-50000000 / 38852541) true))))
            (Tree.witness (96 / 61) false))
          (Tree.witness (96 / 65) false)))))

private theorem cover4LRLLLLRRR : Exterior false true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) :=
  check_sound false true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 cover4LRLLLLRRRTree (by decide +kernel)


private theorem cover4LRLLLLRR : Exterior false true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover4LRLLLLRRL) (hr.symm ▸ cover4LRLLLLRRR)


private theorem cover4LRLLLLR : Exterior false true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover4LRLLLLRL) (hr.symm ▸ cover4LRLLLLRR)


private theorem cover4LRLLLL : Exterior false true true (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover4LRLLLLL) (hr.symm ▸ cover4LRLLLLR)

public theorem cover4LRLLLL_checked : Exterior false true true (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := cover4LRLLLL
private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (-60607241 / 100000000) true))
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
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) 1 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRRTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRR_checked : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) := cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-29 / 48) true)))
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
                    (Tree.witness (-50000000 / 18699419) true))
                  (Tree.witness (-60607241 / 100000000) true)))))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-113 / 192) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-7 / 24) true)
                (Tree.witness (-115 / 192) true))))
          (Tree.witness (-50000000 / 18699419) true))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.witness (-19 / 64) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRRL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (1 / 2), (17 / 32), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (1 / 2), (17 / 32), (1 / 4), (5 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRRRLLTree : Tree :=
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
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-19 / 32) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.witness (-115 / 192) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-50000000 / 38852541) false)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.split
                      (Tree.witness (192 / 41) true)
                      (Tree.split
                        (Tree.witness (-50000000 / 18699419) true)
                        (Tree.witness (25000000 / 5300587) true)))))
                (Tree.witness (-50000000 / 18699419) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-50000000 / 18699419) true))
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.split
                      (Tree.witness (192 / 41) true)
                      (Tree.witness (-60607241 / 100000000) true)))
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-9 / 32) true)
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.split
                        (Tree.witness (-53 / 192) true)
                        (Tree.witness (-60607241 / 100000000) true)))))
                (Tree.witness (-60607241 / 100000000) true))))))
      (Tree.witness (-50000000 / 18699419) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRRRLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-115 / 192) true)
                  (Tree.witness (-50000000 / 18699419) true))
                (Tree.witness (-50000000 / 18699419) true))))))
      (Tree.witness (-50000000 / 18699419) true))
    (Tree.split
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
                    (Tree.witness (-55 / 192) true))
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-9 / 32) true)))
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRRRLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRRRL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) 0 = (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) 0 = (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 18699419) true)
      (Tree.split
        (Tree.witness (-55 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.split
                  (Tree.witness (-7 / 24) true)
                  (Tree.witness (-50000000 / 18699419) true))))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.witness (-192 / 71) true)
            (Tree.witness (-1638027 / 6250000) true)))))
    (Tree.split
      (Tree.witness (-19 / 64) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-7 / 24) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-55 / 192) true)
              (Tree.split
                (Tree.witness (-19 / 64) true)
                (Tree.split
                  (Tree.witness (-55 / 192) true)
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-19 / 32) true)
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-1638027 / 6250000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRRRR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (17 / 32), (9 / 16), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (17 / 32), (9 / 16), (9 / 32), (5 / 16)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRRR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (17 / 32), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (17 / 32), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 4 = (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (17 / 32), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 4 = (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (17 / 32), (9 / 16), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (17 / 32), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 3 = (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (1 / 2), (17 / 32), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 3 = (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (17 / 32), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRRR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRR_checked : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRRTree : Tree :=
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
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false))))
      (Tree.witness (15679283 / 100000000) false)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRRTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRR_checked : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-1638027 / 6250000) true))))
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (192 / 41) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.split
                          (Tree.witness (192 / 41) true)
                          (Tree.witness (-60607241 / 100000000) true))))
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (192 / 41) true))))))
        (Tree.witness (192 / 41) true))
      (Tree.split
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
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (25000000 / 5300587) true)))
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true)))))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true)))))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.split
      (Tree.witness (192 / 41) true)
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRLL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (33 / 128), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (33 / 128), (133 / 512)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRLRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-1638027 / 6250000) true))))
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.witness (192 / 41) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (192 / 41) true))
                (Tree.witness (15679283 / 100000000) false))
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
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRLRLLLLL : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-785 / 2048), (263 / 512), (1053 / 2048), (593 / 1024), (1187 / 2048), (33 / 128), (265 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-785 / 2048), (263 / 512), (1053 / 2048), (593 / 1024), (1187 / 2048), (33 / 128), (265 / 1024)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRLRLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRLRLLLLRLLTree : Tree :=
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
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-192 / 149) false)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-192 / 149) false)))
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
          (Tree.witness (-39 / 64) true)
          (Tree.witness (192 / 41) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (5 / 32) false)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (192 / 41) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRLRLLLLRLL : Exterior false true false (⟨(-183 / 1024), (-731 / 4096), (-393 / 1024), (-785 / 2048), (263 / 512), (1053 / 2048), (1187 / 2048), (297 / 512), (33 / 128), (529 / 2048)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-731 / 4096), (-393 / 1024), (-785 / 2048), (263 / 512), (1053 / 2048), (1187 / 2048), (297 / 512), (33 / 128), (529 / 2048)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRLRLLLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRLRLLLLRLRTree : Tree :=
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
          (Tree.witness (25000000 / 5300587) true))
        (Tree.witness (15679283 / 100000000) false))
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
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (5 / 32) false)
              (Tree.witness (-39 / 64) true))
            (Tree.witness (15679283 / 100000000) false))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRLRLLLLRLR : Exterior false true false (⟨(-731 / 4096), (-365 / 2048), (-393 / 1024), (-785 / 2048), (263 / 512), (1053 / 2048), (1187 / 2048), (297 / 512), (33 / 128), (529 / 2048)⟩ : Box) :=
  check_sound false true false (⟨(-731 / 4096), (-365 / 2048), (-393 / 1024), (-785 / 2048), (263 / 512), (1053 / 2048), (1187 / 2048), (297 / 512), (33 / 128), (529 / 2048)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRLRLLLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRLRLLLLRL : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-785 / 2048), (263 / 512), (1053 / 2048), (1187 / 2048), (297 / 512), (33 / 128), (529 / 2048)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-785 / 2048), (263 / 512), (1053 / 2048), (1187 / 2048), (297 / 512), (33 / 128), (529 / 2048)⟩ : Box) 0 = (⟨(-183 / 1024), (-731 / 4096), (-393 / 1024), (-785 / 2048), (263 / 512), (1053 / 2048), (1187 / 2048), (297 / 512), (33 / 128), (529 / 2048)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-785 / 2048), (263 / 512), (1053 / 2048), (1187 / 2048), (297 / 512), (33 / 128), (529 / 2048)⟩ : Box) 0 = (⟨(-731 / 4096), (-365 / 2048), (-393 / 1024), (-785 / 2048), (263 / 512), (1053 / 2048), (1187 / 2048), (297 / 512), (33 / 128), (529 / 2048)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-785 / 2048), (263 / 512), (1053 / 2048), (1187 / 2048), (297 / 512), (33 / 128), (529 / 2048)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRLRLLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRLRLLLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRLRLLLLRRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRLRLLLLRR : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-785 / 2048), (263 / 512), (1053 / 2048), (1187 / 2048), (297 / 512), (529 / 2048), (265 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-785 / 2048), (263 / 512), (1053 / 2048), (1187 / 2048), (297 / 512), (529 / 2048), (265 / 1024)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRLRLLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRLRLLLLR : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-785 / 2048), (263 / 512), (1053 / 2048), (1187 / 2048), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-785 / 2048), (263 / 512), (1053 / 2048), (1187 / 2048), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) 4 = (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-785 / 2048), (263 / 512), (1053 / 2048), (1187 / 2048), (297 / 512), (33 / 128), (529 / 2048)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-785 / 2048), (263 / 512), (1053 / 2048), (1187 / 2048), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) 4 = (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-785 / 2048), (263 / 512), (1053 / 2048), (1187 / 2048), (297 / 512), (529 / 2048), (265 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-785 / 2048), (263 / 512), (1053 / 2048), (1187 / 2048), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRLRLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRLRLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRLRLLLL : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-785 / 2048), (263 / 512), (1053 / 2048), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-785 / 2048), (263 / 512), (1053 / 2048), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) 3 = (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-785 / 2048), (263 / 512), (1053 / 2048), (593 / 1024), (1187 / 2048), (33 / 128), (265 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-785 / 2048), (263 / 512), (1053 / 2048), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) 3 = (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-785 / 2048), (263 / 512), (1053 / 2048), (1187 / 2048), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-785 / 2048), (263 / 512), (1053 / 2048), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRLRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRLRLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRLRLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (192 / 41) true))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-60607241 / 100000000) true)))))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.split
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
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-1638027 / 6250000) true)))))
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRLRLLLRL : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-785 / 2048), (1053 / 2048), (527 / 1024), (593 / 1024), (1187 / 2048), (33 / 128), (265 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-785 / 2048), (1053 / 2048), (527 / 1024), (593 / 1024), (1187 / 2048), (33 / 128), (265 / 1024)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRLRLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRLRLLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-60607241 / 100000000) true)))))
          (Tree.split
            (Tree.witness (-192 / 149) false)
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.witness (-50000000 / 38852541) false))
      (Tree.split
        (Tree.split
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
                    (Tree.witness (-192 / 149) false))
                  (Tree.witness (-50000000 / 38852541) false))
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.witness (-50000000 / 38852541) false)))
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-39 / 64) true)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRLRLLLRRL : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-785 / 2048), (1053 / 2048), (527 / 1024), (1187 / 2048), (297 / 512), (33 / 128), (529 / 2048)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-785 / 2048), (1053 / 2048), (527 / 1024), (1187 / 2048), (297 / 512), (33 / 128), (529 / 2048)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRLRLLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRLRLLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 149) false)
              (Tree.witness (-60607241 / 100000000) true))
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
            (Tree.witness (-1638027 / 6250000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRLRLLLRRR : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-785 / 2048), (1053 / 2048), (527 / 1024), (1187 / 2048), (297 / 512), (529 / 2048), (265 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-785 / 2048), (1053 / 2048), (527 / 1024), (1187 / 2048), (297 / 512), (529 / 2048), (265 / 1024)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRLRLLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRLRLLLRR : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-785 / 2048), (1053 / 2048), (527 / 1024), (1187 / 2048), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-785 / 2048), (1053 / 2048), (527 / 1024), (1187 / 2048), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) 4 = (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-785 / 2048), (1053 / 2048), (527 / 1024), (1187 / 2048), (297 / 512), (33 / 128), (529 / 2048)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-785 / 2048), (1053 / 2048), (527 / 1024), (1187 / 2048), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) 4 = (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-785 / 2048), (1053 / 2048), (527 / 1024), (1187 / 2048), (297 / 512), (529 / 2048), (265 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-785 / 2048), (1053 / 2048), (527 / 1024), (1187 / 2048), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRLRLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRLRLLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRLRLLLR : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-785 / 2048), (1053 / 2048), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-785 / 2048), (1053 / 2048), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) 3 = (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-785 / 2048), (1053 / 2048), (527 / 1024), (593 / 1024), (1187 / 2048), (33 / 128), (265 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-785 / 2048), (1053 / 2048), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) 3 = (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-785 / 2048), (1053 / 2048), (527 / 1024), (1187 / 2048), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-785 / 2048), (1053 / 2048), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRLRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRLRLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRLRLLL : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-785 / 2048), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-785 / 2048), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) 2 = (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-785 / 2048), (263 / 512), (1053 / 2048), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-785 / 2048), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) 2 = (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-785 / 2048), (1053 / 2048), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-785 / 2048), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRLRLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.witness (25000000 / 5300587) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (192 / 41) true))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (192 / 41) true))))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (25000000 / 5300587) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRLRLLR : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-785 / 2048), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-365 / 2048), (-785 / 2048), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRLRLL : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) 1 = (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-785 / 2048), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) 1 = (⟨(-183 / 1024), (-365 / 2048), (-785 / 2048), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRLRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRLRLRLTree : Tree :=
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
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (25000000 / 5300587) true)))))))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (15679283 / 100000000) false)))))))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))))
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
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRLRLRL : Exterior false true false (⟨(-365 / 2048), (-91 / 512), (-393 / 1024), (-785 / 2048), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-365 / 2048), (-91 / 512), (-393 / 1024), (-785 / 2048), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (25000000 / 5300587) true)))))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRLRLRR : Exterior false true false (⟨(-365 / 2048), (-91 / 512), (-785 / 2048), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-365 / 2048), (-91 / 512), (-785 / 2048), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRLRLR : Exterior false true false (⟨(-365 / 2048), (-91 / 512), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) := by
  have hl : left (⟨(-365 / 2048), (-91 / 512), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) 1 = (⟨(-365 / 2048), (-91 / 512), (-393 / 1024), (-785 / 2048), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-365 / 2048), (-91 / 512), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) 1 = (⟨(-365 / 2048), (-91 / 512), (-785 / 2048), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-365 / 2048), (-91 / 512), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRLRL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) 0 = (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) 0 = (⟨(-365 / 2048), (-91 / 512), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRLRRTree : Tree :=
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
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (25000000 / 5300587) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRLRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (265 / 1024), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (265 / 1024), (133 / 512)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRLR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) 4 = (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) 4 = (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (265 / 1024), (133 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) 3 = (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) 3 = (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRRLTree : Tree :=
  (Tree.split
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
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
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
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-50000000 / 38852541) false)))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (192 / 41) true)))))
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
                (Tree.witness (-1638027 / 6250000) true)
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
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRRL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (37 / 64), (593 / 1024), (33 / 128), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (37 / 64), (593 / 1024), (33 / 128), (133 / 512)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRRRLTree : Tree :=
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
                      (Tree.witness (-50000000 / 38852541) false)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-50000000 / 38852541) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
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
                (Tree.witness (-60607241 / 100000000) true))))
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
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true)))))
        (Tree.witness (-50000000 / 38852541) false))
      (Tree.witness (-39 / 64) true))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRRRL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-50000000 / 38852541) false))))
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 41) true)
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
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.witness (192 / 41) true))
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
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (192 / 41) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-60607241 / 100000000) true))))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRRRRL : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (593 / 1024), (297 / 512), (265 / 1024), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (593 / 1024), (297 / 512), (265 / 1024), (133 / 512)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRRRRRTree : Tree :=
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
        (Tree.witness (-1638027 / 6250000) true))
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
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true)))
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

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRRRRR : Exterior false true false (⟨(-365 / 2048), (-91 / 512), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (593 / 1024), (297 / 512), (265 / 1024), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-365 / 2048), (-91 / 512), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (593 / 1024), (297 / 512), (265 / 1024), (133 / 512)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRRRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (593 / 1024), (297 / 512), (265 / 1024), (133 / 512)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (593 / 1024), (297 / 512), (265 / 1024), (133 / 512)⟩ : Box) 0 = (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (593 / 1024), (297 / 512), (265 / 1024), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (593 / 1024), (297 / 512), (265 / 1024), (133 / 512)⟩ : Box) 0 = (⟨(-365 / 2048), (-91 / 512), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (593 / 1024), (297 / 512), (265 / 1024), (133 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (593 / 1024), (297 / 512), (265 / 1024), (133 / 512)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (593 / 1024), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (593 / 1024), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) 4 = (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (593 / 1024), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) 4 = (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (593 / 1024), (297 / 512), (265 / 1024), (133 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (593 / 1024), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) 3 = (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (37 / 64), (593 / 1024), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) 3 = (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (593 / 1024), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) 2 = (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) 2 = (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRRR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRR_checked : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRR
private def cover6RLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (7 / 32) false)
      (Tree.split
        (Tree.witness (13 / 48) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-89 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (3 / 16) false)
                (Tree.witness (-89 / 192) true))
              (Tree.witness (-11 / 24) true)))
          (Tree.witness (11 / 64) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (23 / 96) false)
              (Tree.witness (96 / 71) false))
            (Tree.split
              (Tree.witness (7 / 32) false)
              (Tree.witness (4 / 3) false)))
          (Tree.witness (19 / 96) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (37 / 192) false)
              (Tree.split
                (Tree.witness (5 / 24) false)
                (Tree.witness (96 / 77) false)))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (17 / 96) false)
                (Tree.split
                  (Tree.witness (7 / 32) false)
                  (Tree.witness (31 / 192) false)))))
          (Tree.witness (15679283 / 100000000) false)))
      (Tree.split
        (Tree.witness (-17 / 32) true)
        (Tree.split
          (Tree.witness (-31 / 64) true)
          (Tree.split
            (Tree.witness (-13 / 24) true)
            (Tree.witness (17 / 96) false))))))

private theorem cover6RLRLRL : Exterior false false true (⟨(0), (1 / 2), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false false true (⟨(0), (1 / 2), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 cover6RLRLRLTree (by decide +kernel)

private def cover6RLRLRRLTree : Tree :=
  (Tree.split
    (Tree.witness (11 / 48) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (13 / 48) false)
            (Tree.split
              (Tree.witness (1 / 4) false)
              (Tree.witness (-97 / 192) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (17 / 64) false)
              (Tree.witness (32 / 3) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-23 / 48) true)
                    (Tree.split
                      (Tree.witness (53 / 192) false)
                      (Tree.witness (-23 / 48) true)))
                  (Tree.witness (-25 / 48) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (23 / 96) false)
                    (Tree.witness (48 / 5) false))
                  (Tree.witness (3 / 16) false)))
              (Tree.split
                (Tree.witness (-33 / 64) true)
                (Tree.split
                  (Tree.witness (-85 / 192) true)
                  (Tree.witness (-25 / 48) true))))))
        (Tree.witness (13 / 64) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (37 / 192) false)
              (Tree.witness (192 / 19) false))
            (Tree.split
              (Tree.witness (35 / 192) false)
              (Tree.split
                (Tree.witness (-91 / 192) true)
                (Tree.witness (-15 / 32) true))))
          (Tree.split
            (Tree.witness (48 / 5) false)
            (Tree.split
              (Tree.split
                (Tree.witness (43 / 192) false)
                (Tree.witness (31 / 192) false))
              (Tree.witness (48 / 5) false))))
        (Tree.witness (31 / 192) false))))

private theorem cover6RLRLRRL : Exterior false false true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false false true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 cover6RLRLRRLTree (by decide +kernel)

private def cover6RLRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (23 / 96) false)
          (Tree.witness (4 / 3) false))
        (Tree.witness (127 / 192) true))
      (Tree.witness (19 / 96) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (17 / 96) false)
            (Tree.split
              (Tree.witness (32 / 25) false)
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.split
          (Tree.witness (17 / 96) false)
          (Tree.split
            (Tree.split
              (Tree.witness (7 / 32) false)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.witness (121 / 192) true)
              (Tree.split
                (Tree.witness (96 / 77) false)
                (Tree.witness (15679283 / 100000000) false))))))
      (Tree.witness (15679283 / 100000000) false)))

private theorem cover6RLRLRRRL : Exterior false false true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false false true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 cover6RLRLRRRLTree (by decide +kernel)

private def cover6RLRLRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-95 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-97 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-15 / 32) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (25 / 96) false)
                    (Tree.witness (-91 / 192) true))
                  (Tree.witness (21 / 32) true)))
              (Tree.witness (-1 / 2) true)))
          (Tree.witness (-97 / 192) true))
        (Tree.split
          (Tree.witness (48 / 37) false)
          (Tree.witness (-13 / 24) true))))
    (Tree.witness (-109 / 192) true))

private theorem cover6RLRLRRRRL : Exterior false false true (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1)⟩ : Box) :=
  check_sound false false true (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 cover6RLRLRRRRLTree (by decide +kernel)

private def cover6RLRLRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-89 / 192) true)
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-31 / 64) true))
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 77) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-91 / 192) true)
                (Tree.split
                  (Tree.witness (-89 / 192) true)
                  (Tree.witness (24 / 19) false)))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (-1 / 2) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-7 / 16) true)
                (Tree.split
                  (Tree.witness (96 / 11) false)
                  (Tree.witness (64 / 51) false)))
              (Tree.witness (11 / 64) false))
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-43 / 96) true))))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.split
            (Tree.witness (-89 / 192) true)
            (Tree.split
              (Tree.witness (-11 / 24) true)
              (Tree.witness (-47 / 96) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 51) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-15 / 32) true))
                  (Tree.witness (24 / 19) false))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (48 / 37) false)
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.split
                      (Tree.witness (192 / 151) false)
                      (Tree.witness (-85 / 192) true)))
                  (Tree.witness (192 / 151) false)))
              (Tree.witness (192 / 163) false)))
          (Tree.split
            (Tree.witness (64 / 53) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-91 / 192) true)
                (Tree.split
                  (Tree.witness (-89 / 192) true)
                  (Tree.witness (6 / 5) false)))
              (Tree.witness (-33 / 64) true))))))
    (Tree.split
      (Tree.witness (35 / 192) false)
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.witness (31 / 192) false)
          (Tree.witness (-53 / 96) true)))))

private theorem cover6RLRLRRRRR : Exterior false false true (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) :=
  check_sound false false true (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) 4 cover6RLRLRRRRRTree (by decide +kernel)


private theorem cover6RLRLRRRR : Exterior false false true (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover6RLRLRRRRL) (hr.symm ▸ cover6RLRLRRRRR)


private theorem cover6RLRLRRR : Exterior false false true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover6RLRLRRRL) (hr.symm ▸ cover6RLRLRRRR)


private theorem cover6RLRLRR : Exterior false false true (⟨(1 / 2), (1), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(1 / 2), (1), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover6RLRLRRL) (hr.symm ▸ cover6RLRLRRR)


private theorem cover6RLRLR : Exterior false false true (⟨(0), (1), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(0), (1 / 2), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(1 / 2), (1), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover6RLRLRL) (hr.symm ▸ cover6RLRLRR)

public theorem cover6RLRLR_checked : Exterior false false true (⟨(0), (1), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := cover6RLRLR
private def cover7LRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (96 / 67) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 127) false)
                  (Tree.witness (-19 / 96) true))
                (Tree.witness (48 / 37) false))
              (Tree.witness (192 / 143) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 71) false)
                  (Tree.witness (-41 / 192) true))
                (Tree.witness (192 / 167) false))
              (Tree.witness (32 / 27) false)))
          (Tree.witness (48 / 35) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 47) false)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 143) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (64 / 51) false)
                    (Tree.witness (192 / 133) false))
                  (Tree.witness (24 / 19) false)))
              (Tree.witness (4 / 3) false)))
          (Tree.witness (3 / 2) false))
        (Tree.split
          (Tree.witness (8 / 7) false)
          (Tree.witness (192 / 163) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (64 / 47) false)
        (Tree.split
          (Tree.witness (192 / 161) false)
          (Tree.witness (192 / 145) false)))
      (Tree.witness (48 / 41) false)))

private theorem cover7LRRLRL : Exterior false false false (⟨(-1), (-1 / 2), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1), (-1 / 2), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 cover7LRRLRLTree (by decide +kernel)

public theorem cover7LRRLRL_checked : Exterior false false false (⟨(-1), (-1 / 2), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := cover7LRRLRL
private def cover7RRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-67 / 96) true)
        (Tree.witness (17 / 96) false))
      (Tree.split
        (Tree.witness (-47 / 64) true)
        (Tree.split
          (Tree.witness (192 / 175) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-49 / 64) true)))
            (Tree.witness (15679283 / 100000000) false)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (43 / 192) false)
                (Tree.witness (-133 / 192) true))
              (Tree.split
                (Tree.witness (15 / 64) false)
                (Tree.witness (23 / 24) false)))
            (Tree.split
              (Tree.witness (-145 / 192) true)
              (Tree.split
                (Tree.witness (41 / 192) false)
                (Tree.witness (-35 / 48) true))))
          (Tree.witness (-149 / 192) true))
        (Tree.split
          (Tree.witness (48 / 43) false)
          (Tree.split
            (Tree.split
              (Tree.witness (31 / 192) false)
              (Tree.split
                (Tree.witness (1 / 6) false)
                (Tree.witness (95 / 96) false)))
            (Tree.witness (15679283 / 100000000) false))))
      (Tree.split
        (Tree.witness (-133 / 192) true)
        (Tree.split
          (Tree.witness (11 / 12) false)
          (Tree.split
            (Tree.witness (11 / 12) false)
            (Tree.split
              (Tree.witness (-155 / 192) true)
              (Tree.witness (47 / 48) false)))))))

private theorem cover7RRRLLL : Exterior false false false (⟨(0), (1 / 2), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false false false (⟨(0), (1 / 2), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 cover7RRRLLLTree (by decide +kernel)

private def cover7RRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-35 / 48) true)
        (Tree.witness (31 / 192) false))
      (Tree.split
        (Tree.witness (-49 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (187 / 192) false))
            (Tree.split
              (Tree.witness (35 / 192) false)
              (Tree.witness (63 / 64) false)))
          (Tree.witness (-47 / 64) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-25 / 32) true)
              (Tree.split
                (Tree.witness (-149 / 192) true)
                (Tree.witness (-37 / 48) true)))
            (Tree.split
              (Tree.witness (-71 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-145 / 192) true)
                  (Tree.witness (11 / 48) false))
                (Tree.split
                  (Tree.witness (-145 / 192) true)
                  (Tree.witness (192 / 161) false)))))
          (Tree.witness (-163 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 175) false)
            (Tree.split
              (Tree.split
                (Tree.witness (11 / 64) false)
                (Tree.witness (63 / 64) false))
              (Tree.witness (192 / 175) false)))
          (Tree.witness (31 / 192) false)))
      (Tree.split
        (Tree.witness (-49 / 64) true)
        (Tree.split
          (Tree.witness (181 / 192) false)
          (Tree.witness (-163 / 192) true)))))

private theorem cover7RRRLLR : Exterior false false false (⟨(1 / 2), (1), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false false false (⟨(1 / 2), (1), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 cover7RRRLLRTree (by decide +kernel)


private theorem cover7RRRLL : Exterior false false false (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(0), (1 / 2), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(1 / 2), (1), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover7RRRLLL) (hr.symm ▸ cover7RRRLLR)

private def cover7RRRLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-157 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 39) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-173 / 192) true)
                      (Tree.split
                        (Tree.witness (48 / 11) true)
                        (Tree.witness (15679283 / 100000000) false)))
                    (Tree.witness (-175 / 192) true))
                  (Tree.witness (-11 / 12) true))
                (Tree.witness (192 / 119) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 15) true)
                  (Tree.witness (-53 / 64) true))
                (Tree.witness (96 / 25) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (7 / 64) false)
                    (Tree.witness (-167 / 192) true))
                  (Tree.witness (-7 / 8) true))
                (Tree.split
                  (Tree.witness (192 / 127) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (48 / 31) false)
                      (Tree.split
                        (Tree.witness (48 / 31) false)
                        (Tree.witness (11 / 192) false)))
                    (Tree.witness (-57 / 64) true))))))
          (Tree.witness (4) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-55 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-7 / 8) true)
                (Tree.witness (192 / 121) false))
              (Tree.witness (-85 / 96) true)))
          (Tree.witness (-179 / 192) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-167 / 192) true))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-91 / 96) true)
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (-23 / 24) true))
                  (Tree.witness (-23 / 24) true)))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.split
                (Tree.witness (5 / 64) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (5 / 64) false)
                    (Tree.split
                      (Tree.witness (-173 / 192) true)
                      (Tree.split
                        (Tree.witness (192 / 53) true)
                        (Tree.witness (-173 / 192) true))))
                  (Tree.witness (13 / 192) false)))
              (Tree.witness (3 / 64) false)))
          (Tree.witness (-181 / 192) true))
        (Tree.witness (-91 / 96) true))))

private theorem cover7RRRLRLLL : Exterior false false false (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false false false (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 cover7RRRLRLLLTree (by decide +kernel)

private def cover7RRRLRLLRLLTree : Tree :=
  (Tree.witness (-53 / 64) true)

private theorem cover7RRRLRLLRLL : Exterior false false false (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 0 cover7RRRLRLLRLLTree (by decide +kernel)

private def cover7RRRLRLLRLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 15) true)
              (Tree.split
                (Tree.witness (-79 / 96) true)
                (Tree.witness (4) true)))
            (Tree.witness (-25 / 32) true))
          (Tree.witness (-53 / 64) true))
        (Tree.witness (-5 / 6) true))
      (Tree.split
        (Tree.witness (96 / 25) true)
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 21) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-155 / 192) true)
                (Tree.witness (192 / 53) true))
              (Tree.split
                (Tree.witness (-5 / 6) true)
                (Tree.witness (3 / 2) false))))
          (Tree.witness (-157 / 192) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-27 / 32) true)
                (Tree.split
                  (Tree.witness (96 / 25) true)
                  (Tree.witness (-163 / 192) true)))
              (Tree.witness (-13 / 16) true))
            (Tree.witness (-157 / 192) true))
          (Tree.witness (-167 / 192) true))
        (Tree.witness (-167 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 17) true)
              (Tree.split
                (Tree.witness (7 / 96) false)
                (Tree.witness (64 / 43) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (48 / 13) true)
                  (Tree.witness (-13 / 16) true))
                (Tree.witness (32 / 9) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (11 / 192) false)
                    (Tree.witness (-5 / 6) true))
                  (Tree.witness (-161 / 192) true))
                (Tree.split
                  (Tree.witness (192 / 133) false)
                  (Tree.split
                    (Tree.witness (3 / 64) false)
                    (Tree.witness (-5 / 6) true))))))
          (Tree.witness (48 / 13) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-163 / 192) true)
                (Tree.witness (32 / 21) false))
              (Tree.witness (1 / 24) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-41 / 48) true)
                (Tree.split
                  (Tree.witness (192 / 133) false)
                  (Tree.witness (-41 / 48) true)))
              (Tree.witness (-5 / 6) true)))
          (Tree.witness (-169 / 192) true)))))

private theorem cover7RRRLRLLRLRLLL : Exterior false false false (⟨(0), (1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound false false false (⟨(0), (1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 3 cover7RRRLRLLRLRLLLTree (by decide +kernel)

private def cover7RRRLRLLRLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-155 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 17) true)
              (Tree.split
                (Tree.witness (-25 / 32) true)
                (Tree.witness (192 / 53) true)))
            (Tree.witness (-145 / 192) true))
          (Tree.witness (-149 / 192) true))
        (Tree.witness (-19 / 24) true)))
    (Tree.split
      (Tree.witness (-161 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-51 / 64) true)
                (Tree.split
                  (Tree.witness (192 / 55) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (96 / 67) false)
                      (Tree.witness (-13 / 16) true))
                    (Tree.witness (-5 / 6) true))))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (1 / 16) false)
                      (Tree.witness (-53 / 64) true))
                    (Tree.witness (-41 / 48) true))
                  (Tree.witness (-41 / 48) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 139) false)
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (64 / 45) false)
                            (Tree.witness (-53 / 64) true))
                          (Tree.witness (96 / 67) false))
                        (Tree.split
                          (Tree.witness (11 / 192) false)
                          (Tree.witness (192 / 139) false))))
                    (Tree.witness (64 / 19) true))
                  (Tree.split
                    (Tree.witness (11 / 192) false)
                    (Tree.witness (-55 / 64) true)))))
            (Tree.split
              (Tree.split
                (Tree.witness (-53 / 64) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-149 / 192) true)
                        (Tree.split
                          (Tree.witness (-13 / 16) true)
                          (Tree.witness (64 / 19) true)))
                      (Tree.witness (-77 / 96) true))
                    (Tree.witness (-79 / 96) true))
                  (Tree.witness (-53 / 64) true)))
              (Tree.split
                (Tree.witness (-161 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-79 / 96) true)
                          (Tree.witness (64 / 47) false))
                        (Tree.split
                          (Tree.witness (-53 / 64) true)
                          (Tree.split
                            (Tree.witness (96 / 71) false)
                            (Tree.witness (-53 / 64) true))))
                      (Tree.witness (-13 / 16) true))
                    (Tree.witness (-161 / 192) true))
                  (Tree.witness (-27 / 32) true)))))
          (Tree.witness (-53 / 64) true))
        (Tree.witness (-5 / 6) true))))

private theorem cover7RRRLRLLRLRLLR : Exterior false false false (⟨(0), (1 / 4), (0), (1 / 4), (3 / 4), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound false false false (⟨(0), (1 / 4), (0), (1 / 4), (3 / 4), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 3 cover7RRRLRLLRLRLLRTree (by decide +kernel)


private theorem cover7RRRLRLLRLRLL : Exterior false false false (⟨(0), (1 / 4), (0), (1 / 4), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (0), (1 / 4), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 2 = (⟨(0), (1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (0), (1 / 4), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 2 = (⟨(0), (1 / 4), (0), (1 / 4), (3 / 4), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1 / 4), (0), (1 / 4), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 2 (hl.symm ▸ cover7RRRLRLLRLRLLL) (hr.symm ▸ cover7RRRLRLLRLRLLR)

private def cover7RRRLRLLRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (96 / 23) true)
      (Tree.witness (-83 / 96) true))
    (Tree.witness (-53 / 64) true))

private theorem cover7RRRLRLLRLRLR : Exterior false false false (⟨(0), (1 / 4), (1 / 4), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound false false false (⟨(0), (1 / 4), (1 / 4), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 2 cover7RRRLRLLRLRLRTree (by decide +kernel)


private theorem cover7RRRLRLLRLRL : Exterior false false false (⟨(0), (1 / 4), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 1 = (⟨(0), (1 / 4), (0), (1 / 4), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 1 = (⟨(0), (1 / 4), (1 / 4), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1 / 4), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 1 (hl.symm ▸ cover7RRRLRLLRLRLL) (hr.symm ▸ cover7RRRLRLLRLRLR)

private def cover7RRRLRLLRLRRTree : Tree :=
  (Tree.witness (-155 / 192) true)

private theorem cover7RRRLRLLRLRR : Exterior false false false (⟨(1 / 4), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound false false false (⟨(1 / 4), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 1 cover7RRRLRLLRLRRTree (by decide +kernel)


private theorem cover7RRRLRLLRLR : Exterior false false false (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 0 = (⟨(0), (1 / 4), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 0 (hl.symm ▸ cover7RRRLRLLRLRL) (hr.symm ▸ cover7RRRLRLLRLRR)


private theorem cover7RRRLRLLRL : Exterior false false false (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover7RRRLRLLRLL) (hr.symm ▸ cover7RRRLRLLRLR)

private def cover7RRRLRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (1 / 12) false)
        (Tree.witness (-83 / 96) true))
      (Tree.witness (-167 / 192) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (11 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (11 / 192) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-43 / 48) true)
                        (Tree.witness (32 / 9) true))
                      (Tree.witness (3 / 64) false))
                    (Tree.split
                      (Tree.witness (-163 / 192) true)
                      (Tree.witness (1 / 24) false))))
                (Tree.witness (1 / 24) false)))
            (Tree.witness (5 / 192) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-55 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (1 / 16) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-41 / 48) true)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (11 / 192) false)
                            (Tree.witness (-41 / 48) true))
                          (Tree.witness (-55 / 64) true)))
                      (Tree.witness (5 / 192) false)))
                  (Tree.witness (-7 / 8) true))
                (Tree.witness (-169 / 192) true)))
            (Tree.witness (1 / 48) false)))
        (Tree.witness (-175 / 192) true))
      (Tree.witness (-11 / 12) true)))

private theorem cover7RRRLRLLRR : Exterior false false false (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) :=
  check_sound false false false (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) 4 cover7RRRLRLLRRTree (by decide +kernel)


private theorem cover7RRRLRLLR : Exterior false false false (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover7RRRLRLLRL) (hr.symm ▸ cover7RRRLRLLRR)


private theorem cover7RRRLRLL : Exterior false false false (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover7RRRLRLLL) (hr.symm ▸ cover7RRRLRLLR)

private def cover7RRRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-167 / 192) true)
        (Tree.split
          (Tree.witness (48 / 11) true)
          (Tree.witness (-31 / 32) true)))
      (Tree.witness (-175 / 192) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-83 / 96) true)
        (Tree.split
          (Tree.witness (192 / 53) true)
          (Tree.witness (-61 / 64) true)))
      (Tree.witness (-173 / 192) true)))

private theorem cover7RRRLRLR : Exterior false false false (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false false false (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 cover7RRRLRLRTree (by decide +kernel)


private theorem cover7RRRLRL : Exterior false false false (⟨(0), (1 / 2), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1 / 2), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover7RRRLRLL) (hr.symm ▸ cover7RRRLRLR)

private def cover7RRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-169 / 192) true)
      (Tree.witness (-7 / 8) true))
    (Tree.witness (-29 / 32) true))

private theorem cover7RRRLRR : Exterior false false false (⟨(1 / 2), (1), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false false false (⟨(1 / 2), (1), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 cover7RRRLRRTree (by decide +kernel)


private theorem cover7RRRLR : Exterior false false false (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(0), (1 / 2), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(1 / 2), (1), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover7RRRLRL) (hr.symm ▸ cover7RRRLRR)


private theorem cover7RRRL : Exterior false false false (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover7RRRLL) (hr.symm ▸ cover7RRRLR)

private def cover7RRRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (187 / 192) false)
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (43 / 48) false)))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-24 / 7) false)
                (Tree.witness (31 / 192) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (175 / 192) false))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.split
                (Tree.witness (-17 / 32) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.witness (23 / 192) false)
                      (Tree.witness (-49 / 96) true)))
                  (Tree.witness (15679283 / 100000000) false)))))
          (Tree.split
            (Tree.witness (-32 / 9) false)
            (Tree.split
              (Tree.witness (175 / 192) false)
              (Tree.split
                (Tree.witness (-64 / 19) false)
                (Tree.split
                  (Tree.witness (169 / 192) false)
                  (Tree.witness (-64 / 17) false))))))
        (Tree.split
          (Tree.witness (9 / 64) false)
          (Tree.split
            (Tree.witness (-32 / 9) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (47 / 48) false)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (61 / 64) false)))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-192 / 49) false)))))
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-96 / 25) false)
                (Tree.witness (5 / 48) false)))
            (Tree.split
              (Tree.witness (3 / 32) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (27 / 32) false)
                  (Tree.witness (17 / 192) false))
                (Tree.witness (13 / 192) false)))))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover7RRRRLLLL : Exterior false false false (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false false false (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 cover7RRRRLLLLTree (by decide +kernel)

private def cover7RRRRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (173 / 192) false)
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (57 / 64) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (27 / 32) false))
        (Tree.witness (15679283 / 100000000) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (179 / 192) false)
              (Tree.witness (-37 / 64) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (7 / 8) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (5 / 96) false)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.split
            (Tree.split
              (Tree.witness (29 / 32) false)
              (Tree.split
                (Tree.witness (-107 / 192) true)
                (Tree.split
                  (Tree.witness (85 / 96) false)
                  (Tree.split
                    (Tree.witness (1 / 24) false)
                    (Tree.witness (7 / 8) false)))))
            (Tree.witness (43 / 48) false))))
      (Tree.split
        (Tree.split
          (Tree.witness (7 / 96) false)
          (Tree.witness (13 / 16) false))
        (Tree.witness (5 / 96) false))))

private theorem cover7RRRRLLLR : Exterior false false false (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false false false (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) 3 cover7RRRRLLLRTree (by decide +kernel)


private theorem cover7RRRRLLL : Exterior false false false (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover7RRRRLLLL) (hr.symm ▸ cover7RRRRLLLR)

private def cover7RRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (173 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-4) false))
              (Tree.witness (43 / 48) false))
            (Tree.witness (11 / 12) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (13 / 96) false)
            (Tree.witness (169 / 192) false))
          (Tree.witness (15679283 / 100000000) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 31) false)
              (Tree.witness (169 / 192) false))
            (Tree.witness (-32 / 9) false))
          (Tree.witness (-96 / 25) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 17) false)
                  (Tree.split
                    (Tree.witness (51 / 64) false)
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.witness (-64 / 15) false))
              (Tree.witness (13 / 16) false))
            (Tree.split
              (Tree.split
                (Tree.witness (13 / 16) false)
                (Tree.witness (-64 / 17) false))
              (Tree.witness (149 / 192) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-192 / 49) false))
              (Tree.split
                (Tree.witness (17 / 192) false)
                (Tree.split
                  (Tree.witness (-96 / 25) false)
                  (Tree.witness (11 / 192) false))))
            (Tree.split
              (Tree.witness (-96 / 23) false)
              (Tree.witness (53 / 64) false))))))
    (Tree.witness (7 / 8) false))

private theorem cover7RRRRLLR : Exterior false false false (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false false false (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 cover7RRRRLLRTree (by decide +kernel)


private theorem cover7RRRRLL : Exterior false false false (⟨(0), (1 / 2), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1 / 2), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover7RRRRLLL) (hr.symm ▸ cover7RRRRLLR)

private def cover7RRRRLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (15679283 / 100000000) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (7 / 64) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-32 / 9) false)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-192 / 55) false))
            (Tree.split
              (Tree.witness (19 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-48 / 13) false)
                  (Tree.split
                    (Tree.witness (1 / 12) false)
                    (Tree.witness (-192 / 137) true)))
                (Tree.witness (1 / 12) false)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-96 / 67) true)
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (7 / 192) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 73) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-16 / 11) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (19 / 192) false)
                  (Tree.split
                    (Tree.witness (11 / 192) false)
                    (Tree.witness (-96 / 71) true)))
                (Tree.witness (5 / 96) false))
              (Tree.split
                (Tree.witness (-96 / 67) true)
                (Tree.witness (1 / 12) false))))))
      (Tree.witness (5 / 64) false)))

private theorem cover7RRRRLRLL : Exterior false false false (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false false false (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 cover7RRRRLRLLTree (by decide +kernel)

private def cover7RRRRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (175 / 192) false))
        (Tree.split
          (Tree.witness (7 / 96) false)
          (Tree.witness (59 / 64) false)))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (5 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (23 / 24) false)
                (Tree.witness (1 / 24) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-37 / 64) true)
                    (Tree.witness (61 / 64) false))
                  (Tree.split
                    (Tree.witness (5 / 192) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (179 / 192) false)
                        (Tree.witness (-192 / 131) true))
                      (Tree.witness (89 / 96) false))))
                (Tree.witness (5 / 96) false)))
            (Tree.split
              (Tree.witness (43 / 48) false)
              (Tree.split
                (Tree.witness (-29 / 48) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (1 / 64) false))))))
        (Tree.split
          (Tree.witness (1 / 96) false)
          (Tree.split
            (Tree.split
              (Tree.witness (11 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (1 / 64) false)
                    (Tree.split
                      (Tree.witness (-24 / 17) true)
                      (Tree.witness (91 / 96) false)))
                  (Tree.split
                    (Tree.witness (1 / 96) false)
                    (Tree.witness (-192 / 133) true)))
                (Tree.witness (5 / 192) false)))
            (Tree.split
              (Tree.witness (11 / 12) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-37 / 64) true)
                  (Tree.split
                    (Tree.witness (-113 / 192) true)
                    (Tree.witness (59 / 64) false)))
                (Tree.witness (1 / 192) false))))))
      (Tree.witness (1 / 48) false)))

private theorem cover7RRRRLRLR : Exterior false false false (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false false false (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) 3 cover7RRRRLRLRTree (by decide +kernel)


private theorem cover7RRRRLRL : Exterior false false false (⟨(1 / 2), (1), (0), (1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(1 / 2), (1), (0), (1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover7RRRRLRLL) (hr.symm ▸ cover7RRRRLRLR)

private def cover7RRRRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (1 / 6) false)
                  (Tree.witness (-50000000 / 38852541) true))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (175 / 192) false))
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-4) false))
            (Tree.witness (57 / 64) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (59 / 64) false))
          (Tree.split
            (Tree.split
              (Tree.witness (181 / 192) false)
              (Tree.witness (-50000000 / 38852541) true))
            (Tree.witness (173 / 192) false))))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-24 / 7) false)
            (Tree.split
              (Tree.split
                (Tree.witness (185 / 192) false)
                (Tree.split
                  (Tree.witness (175 / 192) false)
                  (Tree.split
                    (Tree.witness (5 / 64) false)
                    (Tree.witness (173 / 192) false))))
              (Tree.witness (-192 / 53) false)))
          (Tree.witness (-96 / 25) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 37) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (5 / 64) false)
                    (Tree.witness (175 / 192) false))
                  (Tree.split
                    (Tree.witness (17 / 192) false)
                    (Tree.witness (59 / 64) false))))
              (Tree.witness (-192 / 137) true)))
          (Tree.witness (-50000000 / 38852541) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-64 / 15) false))
            (Tree.witness (1 / 12) false))
          (Tree.split
            (Tree.witness (-192 / 41) false)
            (Tree.split
              (Tree.witness (3 / 32) false)
              (Tree.witness (-32 / 7) false))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-96 / 25) false)
                (Tree.witness (1 / 16) false)))
            (Tree.witness (1 / 12) false))
          (Tree.split
            (Tree.witness (-50000000 / 38852541) true)
            (Tree.split
              (Tree.witness (7 / 64) false)
              (Tree.witness (-192 / 37) false)))))))

private theorem cover7RRRRLRRL : Exterior false false false (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false false false (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 cover7RRRRLRRLTree (by decide +kernel)

private def cover7RRRRLRRRTree : Tree :=
  (Tree.split
    (Tree.witness (29 / 32) false)
    (Tree.split
      (Tree.witness (181 / 192) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (11 / 192) false)
            (Tree.witness (77 / 96) false))
          (Tree.witness (155 / 192) false))
        (Tree.split
          (Tree.split
            (Tree.witness (1 / 24) false)
            (Tree.witness (79 / 96) false))
          (Tree.witness (53 / 64) false)))))

private theorem cover7RRRRLRRR : Exterior false false false (⟨(1 / 2), (1), (1 / 2), (1), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false false false (⟨(1 / 2), (1), (1 / 2), (1), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) 3 cover7RRRRLRRRTree (by decide +kernel)


private theorem cover7RRRRLRR : Exterior false false false (⟨(1 / 2), (1), (1 / 2), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (1 / 2), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (1 / 2), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(1 / 2), (1), (1 / 2), (1), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(1 / 2), (1), (1 / 2), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover7RRRRLRRL) (hr.symm ▸ cover7RRRRLRRR)


private theorem cover7RRRRLR : Exterior false false false (⟨(1 / 2), (1), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(1 / 2), (1), (0), (1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(1 / 2), (1), (1 / 2), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(1 / 2), (1), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover7RRRRLRL) (hr.symm ▸ cover7RRRRLRR)


private theorem cover7RRRRL : Exterior false false false (⟨(0), (1), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(0), (1 / 2), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(1 / 2), (1), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover7RRRRLL) (hr.symm ▸ cover7RRRRLR)

private def cover7RRRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (3 / 32) false)
      (Tree.witness (11 / 192) false))
    (Tree.witness (3 / 64) false))

private theorem cover7RRRRRLL : Exterior false false false (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false false false (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 cover7RRRRRLLTree (by decide +kernel)

private def cover7RRRRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (17 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1) true))
              (Tree.split
                (Tree.witness (3 / 32) false)
                (Tree.witness (-1) true)))
            (Tree.witness (17 / 192) false)))
        (Tree.witness (1 / 12) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-1) true))
        (Tree.witness (-1) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 12) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (1 / 12) false)
                    (Tree.witness (3 / 4) false))
                  (Tree.witness (7 / 96) false))
                (Tree.witness (7 / 96) false)))
            (Tree.witness (11 / 192) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (71 / 96) false)
                  (Tree.witness (17 / 192) false))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (11 / 192) false)))
              (Tree.split
                (Tree.split
                  (Tree.witness (23 / 32) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-64 / 15) false)
                      (Tree.witness (13 / 192) false))
                    (Tree.witness (47 / 64) false)))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1 / 4) true)
                        (Tree.witness (192 / 35) true))
                      (Tree.witness (1 / 16) false))
                    (Tree.witness (133 / 192) false))
                  (Tree.split
                    (Tree.witness (11 / 192) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1) true)
                        (Tree.split
                          (Tree.witness (-192 / 43) false)
                          (Tree.witness (-1) true)))
                      (Tree.witness (3 / 64) false))))))
            (Tree.split
              (Tree.witness (7 / 96) false)
              (Tree.split
                (Tree.witness (23 / 32) false)
                (Tree.witness (5 / 96) false)))))
        (Tree.witness (1 / 12) false))
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.witness (1 / 32) false))))

private theorem cover7RRRRRLRL : Exterior false false false (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false false false (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) 3 cover7RRRRRLRLTree (by decide +kernel)

private def cover7RRRRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (5 / 64) false)
          (Tree.witness (41 / 48) false))
        (Tree.witness (1 / 16) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (5 / 96) false)
            (Tree.split
              (Tree.witness (-47 / 48) true)
              (Tree.witness (1 / 192) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.witness (1 / 32) false))
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.witness (1 / 48) false))))
        (Tree.witness (-1) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (37 / 48) false)
        (Tree.witness (5 / 192) false))
      (Tree.witness (1 / 96) false)))

private theorem cover7RRRRRLRR : Exterior false false false (⟨(0), (1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false false false (⟨(0), (1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) 3 cover7RRRRRLRRTree (by decide +kernel)


private theorem cover7RRRRRLR : Exterior false false false (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover7RRRRRLRL) (hr.symm ▸ cover7RRRRRLRR)


private theorem cover7RRRRRL : Exterior false false false (⟨(0), (1 / 2), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1 / 2), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover7RRRRRLL) (hr.symm ▸ cover7RRRRRLR)

private def cover7RRRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (1 / 24) false)
    (Tree.split
      (Tree.split
        (Tree.witness (-89 / 96) true)
        (Tree.witness (5 / 96) false))
      (Tree.witness (1 / 24) false)))

private theorem cover7RRRRRR : Exterior false false false (⟨(1 / 2), (1), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false false false (⟨(1 / 2), (1), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 cover7RRRRRRTree (by decide +kernel)


private theorem cover7RRRRR : Exterior false false false (⟨(0), (1), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(0), (1 / 2), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(1 / 2), (1), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover7RRRRRL) (hr.symm ▸ cover7RRRRRR)


private theorem cover7RRRR : Exterior false false false (⟨(0), (1), (0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1), (0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover7RRRRL) (hr.symm ▸ cover7RRRRR)


private theorem cover7RRR : Exterior false false false (⟨(0), (1), (0), (1), (0), (1), (-1), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (0), (1), (-1), (1), (-1), (1)⟩ : Box) 3 = (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (-1), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (0), (1), (-1), (1), (-1), (1)⟩ : Box) 3 = (⟨(0), (1), (0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1), (0), (1), (0), (1), (-1), (1), (-1), (1)⟩ : Box) 3 (hl.symm ▸ cover7RRRL) (hr.symm ▸ cover7RRRR)

public theorem cover7RRR_checked : Exterior false false false (⟨(0), (1), (0), (1), (0), (1), (-1), (1), (-1), (1)⟩ : Box) := cover7RRR

end CFM.Six.PhaseCover
