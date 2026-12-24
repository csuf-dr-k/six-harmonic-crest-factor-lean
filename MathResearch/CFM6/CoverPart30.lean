module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover1RLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (64 / 21) false)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (19 / 32) false))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.split
                  (Tree.witness (64 / 21) false)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (192 / 73) false))))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (96 / 35) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (-131 / 192) true)
                (Tree.witness (192 / 67) false))
              (Tree.witness (-133 / 192) true)))))
      (Tree.split
        (Tree.witness (192 / 61) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (24 / 7) false)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.split
                  (Tree.witness (192 / 59) false)
                  (Tree.witness (-7 / 12) true)))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (16 / 5) false)
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.split
              (Tree.split
                (Tree.witness (16 / 5) false)
                (Tree.split
                  (Tree.witness (192 / 55) false)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (32 / 11) false)))
          (Tree.witness (64 / 23) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 67) false)
              (Tree.witness (-35 / 48) true))
            (Tree.witness (-137 / 192) true)))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192) true)
            (Tree.witness (192 / 61) false))
          (Tree.witness (32 / 11) false))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 23) false)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (96 / 37) false)))
            (Tree.witness (192 / 71) false))))))

private theorem cover1RLRLLL : Exterior true true false (⟨(0), (1 / 2), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true true false (⟨(0), (1 / 2), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 cover1RLRLLLTree (by decide +kernel)

private def cover1RLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 53) false)
        (Tree.split
          (Tree.witness (192 / 55) false)
          (Tree.witness (192 / 67) false)))
      (Tree.witness (96 / 31) false))
    (Tree.split
      (Tree.split
        (Tree.witness (64 / 21) false)
        (Tree.witness (-65 / 96) true))
      (Tree.split
        (Tree.witness (192 / 61) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (64 / 21) false))
          (Tree.witness (48 / 17) false)))))

private theorem cover1RLRLLR : Exterior true true false (⟨(1 / 2), (1), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true true false (⟨(1 / 2), (1), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 cover1RLRLLRTree (by decide +kernel)


private theorem cover1RLRLL : Exterior true true false (⟨(0), (1), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(0), (1 / 2), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(1 / 2), (1), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(0), (1), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover1RLRLLL) (hr.symm ▸ cover1RLRLLR)

private def cover1RLRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (41 / 64) false)
          (Tree.split
            (Tree.witness (4 / 3) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 21) false)
                  (Tree.witness (59 / 96) false))
                (Tree.witness (192 / 151) true))
              (Tree.witness (48 / 17) false))))
        (Tree.witness (37 / 64) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (35 / 64) false)
            (Tree.split
              (Tree.witness (113 / 192) false)
              (Tree.witness (9 / 16) false)))
          (Tree.split
            (Tree.witness (96 / 79) true)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 157) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (9 / 16) false)))
              (Tree.witness (192 / 83) false))))
        (Tree.witness (17 / 32) false)))
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 71) false)
        (Tree.split
          (Tree.witness (9 / 16) false)
          (Tree.split
            (Tree.witness (48 / 41) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 161) true)
                  (Tree.witness (53 / 96) false))
                (Tree.witness (35 / 64) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 73) false)
                  (Tree.split
                    (Tree.witness (-67 / 192) true)
                    (Tree.witness (96 / 85) true)))
                (Tree.witness (8 / 7) true))))))
      (Tree.split
        (Tree.witness (64 / 27) false)
        (Tree.witness (25 / 48) false))))

private theorem cover1RLRLRLL : Exterior true true false (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true true false (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 cover1RLRLRLLTree (by decide +kernel)

private def cover1RLRLRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (61 / 96) false)
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 11) false)
              (Tree.witness (115 / 192) false))
            (Tree.witness (48 / 19) false)))
        (Tree.split
          (Tree.witness (31 / 48) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-151 / 192) true)
              (Tree.witness (59 / 96) false))
            (Tree.split
              (Tree.witness (-149 / 192) true)
              (Tree.witness (7 / 12) false)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (11 / 16) false)
                (Tree.witness (-3 / 4) true))
              (Tree.witness (2 / 3) false))
            (Tree.split
              (Tree.witness (-139 / 192) true)
              (Tree.witness (119 / 192) false)))
          (Tree.witness (8 / 3) false))
        (Tree.split
          (Tree.witness (-71 / 96) true)
          (Tree.witness (-161 / 192) true))))
    (Tree.split
      (Tree.witness (37 / 64) false)
      (Tree.split
        (Tree.split
          (Tree.witness (59 / 96) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (7 / 12) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (113 / 192) false)
                    (Tree.witness (192 / 71) false))
                  (Tree.split
                    (Tree.witness (1 / 96) false)
                    (Tree.witness (48 / 19) false))))
              (Tree.split
                (Tree.witness (35 / 64) false)
                (Tree.split
                  (Tree.witness (107 / 192) false)
                  (Tree.witness (1 / 192) false))))
            (Tree.witness (7 / 12) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (-1 / 96) false)
            (Tree.witness (115 / 192) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (39 / 64) false)
                (Tree.witness (-179 / 192) true))
              (Tree.split
                (Tree.witness (37 / 64) false)
                (Tree.witness (-1 / 64) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (109 / 192) false)
                (Tree.witness (-5 / 6) true))
              (Tree.witness (109 / 192) false)))))))

private theorem cover1RLRLRLRLL : Exterior true true false (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) :=
  check_sound true true false (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 cover1RLRLRLRLLTree (by decide +kernel)

private def cover1RLRLRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (29 / 48) false)
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (96 / 41) false))
        (Tree.split
          (Tree.split
            (Tree.witness (119 / 192) false)
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-19 / 24) true)
              (Tree.witness (9 / 16) false))
            (Tree.witness (-25 / 32) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (29 / 48) false))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (12 / 5) false))
        (Tree.witness (-19 / 24) true)))
    (Tree.split
      (Tree.witness (13 / 24) false)
      (Tree.split
        (Tree.witness (9 / 16) false)
        (Tree.split
          (Tree.split
            (Tree.witness (37 / 64) false)
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (9 / 16) false)))))

private theorem cover1RLRLRLRLR : Exterior true true false (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) :=
  check_sound true true false (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) 4 cover1RLRLRLRLRTree (by decide +kernel)


private theorem cover1RLRLRLRL : Exterior true true false (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover1RLRLRLRLL) (hr.symm ▸ cover1RLRLRLRLR)

private def cover1RLRLRLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192 / 71) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 35) false)
            (Tree.split
              (Tree.witness (121 / 192) false)
              (Tree.witness (12 / 5) false)))
          (Tree.witness (48 / 19) false))
        (Tree.witness (48 / 19) false)))
    (Tree.witness (64 / 25) false))

private theorem cover1RLRLRLRRLL : Exterior true true false (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true true false (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 0 cover1RLRLRLRRLLTree (by decide +kernel)

private def cover1RLRLRLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (7 / 12) false)
      (Tree.split
        (Tree.split
          (Tree.witness (32 / 13) false)
          (Tree.witness (-67 / 192) true))
        (Tree.witness (96 / 41) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (55 / 96) false)
            (Tree.split
              (Tree.witness (59 / 96) false)
              (Tree.witness (-61 / 64) true)))
          (Tree.witness (55 / 96) false))
        (Tree.witness (9 / 16) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 27) false)
              (Tree.split
                (Tree.witness (19 / 32) false)
                (Tree.witness (96 / 43) false)))
            (Tree.split
              (Tree.witness (12 / 5) false)
              (Tree.witness (-63 / 64) true)))
          (Tree.split
            (Tree.witness (113 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (107 / 192) false))
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (96 / 43) false)))
              (Tree.witness (-1) true))))
        (Tree.split
          (Tree.witness (12 / 5) false)
          (Tree.witness (9 / 16) false)))))

private theorem cover1RLRLRLRRLRL : Exterior true true false (⟨(0), (1 / 4), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound true true false (⟨(0), (1 / 4), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 1 cover1RLRLRLRRLRLTree (by decide +kernel)

private def cover1RLRLRLRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (32 / 13) false)
          (Tree.split
            (Tree.split
              (Tree.witness (35 / 64) false)
              (Tree.split
                (Tree.witness (9 / 16) false)
                (Tree.split
                  (Tree.witness (-191 / 192) true)
                  (Tree.witness (53 / 96) false))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (96 / 37) false)
                    (Tree.witness (9 / 16) false))
                  (Tree.witness (13 / 24) false))
                (Tree.witness (32 / 13) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.split
                    (Tree.witness (-31 / 32) true)
                    (Tree.split
                      (Tree.witness (13 / 24) false)
                      (Tree.witness (-1) true))))
                (Tree.witness (-1) true)))))
        (Tree.split
          (Tree.witness (192 / 73) false)
          (Tree.split
            (Tree.witness (101 / 192) false)
            (Tree.witness (32 / 13) false))))
      (Tree.split
        (Tree.split
          (Tree.witness (96 / 37) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-65 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (64 / 27) false))
                (Tree.witness (16 / 7) false)))
            (Tree.witness (32 / 13) false)))
        (Tree.witness (32 / 13) false)))
    (Tree.split
      (Tree.split
        (Tree.witness (-61 / 64) true)
        (Tree.split
          (Tree.witness (192 / 83) false)
          (Tree.split
            (Tree.witness (9 / 16) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-63 / 64) true)
                  (Tree.witness (35 / 64) false))
                (Tree.witness (192 / 79) false))
              (Tree.witness (-1) true)))))
      (Tree.split
        (Tree.witness (-47 / 48) true)
        (Tree.witness (64 / 29) false))))

private theorem cover1RLRLRLRRLRR : Exterior true true false (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound true true false (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 1 cover1RLRLRLRRLRRTree (by decide +kernel)


private theorem cover1RLRLRLRRLR : Exterior true true false (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 0 = (⟨(0), (1 / 4), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 0 (hl.symm ▸ cover1RLRLRLRRLRL) (hr.symm ▸ cover1RLRLRLRRLRR)


private theorem cover1RLRLRLRRL : Exterior true true false (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover1RLRLRLRRLL) (hr.symm ▸ cover1RLRLRLRRLR)

private def cover1RLRLRLRRRTree : Tree :=
  (Tree.split
    (Tree.witness (12 / 5) false)
    (Tree.split
      (Tree.witness (107 / 192) false)
      (Tree.witness (24 / 11) false)))

private theorem cover1RLRLRLRRR : Exterior true true false (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) :=
  check_sound true true false (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) 4 cover1RLRLRLRRRTree (by decide +kernel)


private theorem cover1RLRLRLRR : Exterior true true false (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover1RLRLRLRRL) (hr.symm ▸ cover1RLRLRLRRR)


private theorem cover1RLRLRLR : Exterior true true false (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover1RLRLRLRL) (hr.symm ▸ cover1RLRLRLRR)


private theorem cover1RLRLRL : Exterior true true false (⟨(0), (1 / 2), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(0), (1 / 2), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover1RLRLRLL) (hr.symm ▸ cover1RLRLRLR)

private def cover1RLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (32 / 25) true)
        (Tree.split
          (Tree.split
            (Tree.witness (7 / 12) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (29 / 48) false)
                    (Tree.witness (1 / 64) false))
                  (Tree.witness (1 / 96) false))
                (Tree.witness (115 / 192) false))
              (Tree.witness (192 / 161) true)))
          (Tree.split
            (Tree.witness (192 / 161) true)
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 192) false)
                (Tree.split
                  (Tree.witness (64 / 23) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (55 / 96) false)
                      (Tree.witness (-7 / 192) false))
                    (Tree.witness (-1 / 64) false))))
              (Tree.witness (192 / 65) false)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 51) true)
            (Tree.split
              (Tree.split
                (Tree.witness (24 / 19) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (192 / 161) true)))
              (Tree.witness (96 / 37) false)))
          (Tree.split
            (Tree.witness (192 / 155) true)
            (Tree.witness (192 / 77) false)))
        (Tree.witness (48 / 43) true)))
    (Tree.witness (96 / 83) true))

private theorem cover1RLRLRRL : Exterior true true false (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true true false (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 cover1RLRLRRLTree (by decide +kernel)

private def cover1RLRLRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-145 / 192) true)
              (Tree.witness (5 / 192) false))
            (Tree.witness (192 / 73) false))
          (Tree.witness (192 / 65) false))
        (Tree.witness (-53 / 64) true))
      (Tree.split
        (Tree.witness (192 / 65) false)
        (Tree.witness (-53 / 64) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (1 / 96) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (48 / 17) false)
                  (Tree.witness (1 / 192) false))
                (Tree.witness (1 / 64) false))
              (Tree.witness (1 / 96) false))
            (Tree.split
              (Tree.witness (192 / 71) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (35 / 64) false)
                  (Tree.split
                    (Tree.witness (-1 / 32) false)
                    (Tree.witness (48 / 19) false)))
                (Tree.witness (64 / 25) false)))))
        (Tree.split
          (Tree.witness (-7 / 192) false)
          (Tree.split
            (Tree.witness (-23 / 24) true)
            (Tree.split
              (Tree.witness (-57 / 64) true)
              (Tree.witness (-5 / 192) false)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-5 / 192) false)
          (Tree.witness (96 / 35) false))
        (Tree.witness (-1 / 48) false))))

private theorem cover1RLRLRRRLL : Exterior true true false (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) :=
  check_sound true true false (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 cover1RLRLRRRLLTree (by decide +kernel)

private def cover1RLRLRRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 77) false)
          (Tree.witness (-37 / 48) true))
        (Tree.witness (64 / 25) false))
      (Tree.witness (-53 / 64) true))
    (Tree.witness (192 / 83) false))

private theorem cover1RLRLRRRLRL : Exterior true true false (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) :=
  check_sound true true false (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 0 cover1RLRLRRRLRLTree (by decide +kernel)

private def cover1RLRLRRRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (113 / 192) false)
            (Tree.split
              (Tree.witness (115 / 192) false)
              (Tree.split
                (Tree.witness (-3 / 64) false)
                (Tree.witness (48 / 19) false))))
          (Tree.split
            (Tree.witness (9 / 16) false)
            (Tree.split
              (Tree.witness (9 / 16) false)
              (Tree.witness (-11 / 192) false))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (107 / 192) false)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.split
              (Tree.witness (48 / 43) true)
              (Tree.witness (-35 / 48) true)))
          (Tree.split
            (Tree.witness (103 / 192) false)
            (Tree.split
              (Tree.witness (103 / 192) false)
              (Tree.split
                (Tree.witness (-19 / 32) true)
                (Tree.witness (103 / 192) false))))))
      (Tree.witness (192 / 173) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (115 / 192) false)
              (Tree.witness (-27 / 32) true))
            (Tree.witness (-1 / 32) false))
          (Tree.witness (-1 / 16) false))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-1 / 16) false)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-60607241 / 100000000) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-83 / 96) true)
          (Tree.split
            (Tree.witness (9 / 16) false)
            (Tree.split
              (Tree.witness (12 / 5) false)
              (Tree.witness (-59 / 64) true))))
        (Tree.split
          (Tree.witness (-7 / 8) true)
          (Tree.split
            (Tree.witness (17 / 32) false)
            (Tree.witness (24 / 11) false))))))

private theorem cover1RLRLRRRLRRL : Exterior true true false (⟨(1 / 2), (3 / 4), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) :=
  check_sound true true false (⟨(1 / 2), (3 / 4), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 1 cover1RLRLRRRLRRLTree (by decide +kernel)

private def cover1RLRLRRRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (32 / 13) false)
          (Tree.witness (-7 / 192) false))
        (Tree.split
          (Tree.witness (64 / 29) false)
          (Tree.split
            (Tree.split
              (Tree.witness (12 / 11) true)
              (Tree.split
                (Tree.witness (-11 / 192) false)
                (Tree.witness (192 / 85) false)))
            (Tree.split
              (Tree.witness (64 / 59) true)
              (Tree.witness (192 / 91) false)))))
      (Tree.witness (12 / 5) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-3 / 64) false)
        (Tree.split
          (Tree.witness (-25 / 32) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (64 / 29) false))
              (Tree.witness (-151 / 192) true))
            (Tree.witness (-1 / 16) false))))
      (Tree.witness (16 / 7) false)))

private theorem cover1RLRLRRRLRRR : Exterior true true false (⟨(3 / 4), (1), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) :=
  check_sound true true false (⟨(3 / 4), (1), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 1 cover1RLRLRRRLRRRTree (by decide +kernel)


private theorem cover1RLRLRRRLRR : Exterior true true false (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 0 = (⟨(1 / 2), (3 / 4), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 0 = (⟨(3 / 4), (1), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 0 (hl.symm ▸ cover1RLRLRRRLRRL) (hr.symm ▸ cover1RLRLRRRLRRR)


private theorem cover1RLRLRRRLR : Exterior true true false (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) 4 = (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) 4 = (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover1RLRLRRRLRL) (hr.symm ▸ cover1RLRLRRRLRR)


private theorem cover1RLRLRRRL : Exterior true true false (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover1RLRLRRRLL) (hr.symm ▸ cover1RLRLRRRLR)

private def cover1RLRLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (64 / 23) false)
      (Tree.split
        (Tree.split
          (Tree.witness (48 / 19) false)
          (Tree.witness (-23 / 24) true))
        (Tree.witness (96 / 37) false)))
    (Tree.witness (192 / 83) false))

private theorem cover1RLRLRRRR : Exterior true true false (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true true false (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) 3 cover1RLRLRRRRTree (by decide +kernel)


private theorem cover1RLRLRRR : Exterior true true false (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover1RLRLRRRL) (hr.symm ▸ cover1RLRLRRRR)


private theorem cover1RLRLRR : Exterior true true false (⟨(1 / 2), (1), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(1 / 2), (1), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover1RLRLRRL) (hr.symm ▸ cover1RLRLRRR)


private theorem cover1RLRLR : Exterior true true false (⟨(0), (1), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(0), (1 / 2), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(1 / 2), (1), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(0), (1), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover1RLRLRL) (hr.symm ▸ cover1RLRLRR)


private theorem cover1RLRL : Exterior true true false (⟨(0), (1), (-1), (0), (0), (1), (-1), (0), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (0), (1), (-1), (0), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (0), (1), (-1), (0), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(0), (1), (-1), (0), (0), (1), (-1), (0), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover1RLRLL) (hr.symm ▸ cover1RLRLR)

private def cover1RLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (79 / 192) false)
                (Tree.witness (-45 / 64) true))
              (Tree.witness (-17 / 24) true)))
          (Tree.witness (-17 / 24) true)))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-45 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-17 / 24) true)
              (Tree.witness (48 / 17) false)))
          (Tree.witness (-35 / 48) true)))
      (Tree.witness (-17 / 24) true)))

private theorem cover1RLRRL : Exterior true true false (⟨(0), (1), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true true false (⟨(0), (1), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 cover1RLRRLTree (by decide +kernel)

private def cover1RLRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (15 / 32) false))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.split
                (Tree.witness (11 / 24) false)
                (Tree.witness (-71 / 96) true)))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (89 / 192) false))
                (Tree.witness (-77 / 96) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-23 / 32) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-151 / 192) true)
                  (Tree.witness (89 / 192) false))
                (Tree.witness (-53 / 64) true)))
            (Tree.witness (-49 / 64) true)))
        (Tree.split
          (Tree.witness (23 / 48) false)
          (Tree.split
            (Tree.witness (91 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (97 / 192) false)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (89 / 192) false)))))
      (Tree.split
        (Tree.witness (-155 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (29 / 64) false)
                (Tree.witness (-35 / 48) true))
              (Tree.witness (25 / 64) false))
            (Tree.split
              (Tree.witness (-3 / 4) true)
              (Tree.split
                (Tree.witness (83 / 192) false)
                (Tree.witness (-163 / 192) true))))
          (Tree.witness (-149 / 192) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (5 / 12) false)
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 29) false)
                (Tree.witness (-145 / 192) true))
              (Tree.split
                (Tree.witness (96 / 41) false)
                (Tree.witness (19 / 48) false))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (8 / 7) true)
                (Tree.witness (-79 / 96) true))
              (Tree.split
                (Tree.witness (16 / 7) false)
                (Tree.witness (73 / 192) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (16 / 7) false)
                (Tree.witness (-27 / 32) true))
              (Tree.split
                (Tree.witness (12 / 5) false)
                (Tree.witness (-53 / 64) true)))))
        (Tree.witness (83 / 192) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (65 / 192) false)
            (Tree.witness (-5 / 6) true))
          (Tree.witness (-41 / 48) true))
        (Tree.split
          (Tree.witness (35 / 96) false)
          (Tree.split
            (Tree.witness (17 / 48) false)
            (Tree.split
              (Tree.witness (-85 / 96) true)
              (Tree.witness (17 / 48) false)))))))

private theorem cover1RLRRRLL : Exterior true true false (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true true false (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 cover1RLRRRLLTree (by decide +kernel)

private def cover1RLRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (31 / 64) false))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-51 / 64) true)
                  (Tree.witness (89 / 192) false))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.witness (-155 / 192) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 83) false)
                (Tree.witness (-5 / 6) true))
              (Tree.witness (64 / 29) false))
            (Tree.witness (-19 / 24) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-53 / 64) true)
              (Tree.witness (192 / 85) false))
            (Tree.witness (-41 / 48) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (85 / 192) false)
            (Tree.witness (192 / 101) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (23 / 48) false)
                (Tree.witness (-5 / 6) true))
              (Tree.witness (192 / 95) false))
            (Tree.witness (48 / 25) false))))
      (Tree.split
        (Tree.witness (-55 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-27 / 32) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-83 / 96) true)
                  (Tree.witness (23 / 64) false))
                (Tree.witness (-29 / 32) true)))
            (Tree.witness (-175 / 192) true))
          (Tree.witness (-59 / 64) true)))))

private theorem cover1RLRRRLR : Exterior true true false (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true true false (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 cover1RLRRRLRTree (by decide +kernel)


private theorem cover1RLRRRL : Exterior true true false (⟨(0), (1 / 2), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(0), (1 / 2), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover1RLRRRLL) (hr.symm ▸ cover1RLRRRLR)

private def cover1RLRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-47 / 64) true)
              (Tree.split
                (Tree.witness (96 / 79) true)
                (Tree.witness (-27 / 32) true)))
            (Tree.witness (-151 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-149 / 192) true)
                  (Tree.witness (64 / 55) true))
                (Tree.witness (-157 / 192) true))
              (Tree.split
                (Tree.witness (192 / 83) false)
                (Tree.witness (-27 / 32) true)))
            (Tree.witness (-49 / 64) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (97 / 192) false)
                (Tree.split
                  (Tree.witness (-25 / 32) true)
                  (Tree.witness (91 / 192) false)))
              (Tree.witness (11 / 24) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-137 / 192) true)
                    (Tree.split
                      (Tree.witness (48 / 43) true)
                      (Tree.witness (-3 / 4) true)))
                  (Tree.witness (25 / 48) false))
                (Tree.witness (-49 / 64) true))
              (Tree.split
                (Tree.witness (185 / 192) true)
                (Tree.witness (-157 / 192) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (191 / 192) true)
                (Tree.split
                  (Tree.witness (-71 / 96) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (91 / 192) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (31 / 64) false)
                          (Tree.witness (-25 / 32) true))
                        (Tree.witness (11 / 24) false)))
                    (Tree.split
                      (Tree.witness (192 / 187) true)
                      (Tree.split
                        (Tree.witness (-192 / 65) true)
                        (Tree.witness (15 / 16) true))))))
              (Tree.witness (61 / 64) true))
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 91) true)
                (Tree.witness (-137 / 192) true))
              (Tree.witness (187 / 192) true)))))
      (Tree.witness (-51 / 64) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 27) false)
                (Tree.witness (-163 / 192) true))
              (Tree.split
                (Tree.witness (191 / 192) true)
                (Tree.witness (-5 / 6) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 77) false)
                (Tree.witness (-55 / 64) true))
              (Tree.witness (192 / 83) false)))
          (Tree.witness (96 / 43) false))
        (Tree.witness (15 / 16) true))
      (Tree.witness (-7 / 8) true)))

private theorem cover1RLRRRRL : Exterior true true false (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true true false (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 cover1RLRRRRLTree (by decide +kernel)

private def cover1RLRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-79 / 96) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-161 / 192) true)
                  (Tree.witness (63 / 64) true))
                (Tree.witness (-7 / 8) true)))
            (Tree.witness (-79 / 96) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-37 / 48) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (61 / 64) true))
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-115 / 192) true)
                        (Tree.witness (91 / 96) true))
                      (Tree.witness (-60607241 / 100000000) true))))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.split
                (Tree.witness (95 / 96) true)
                (Tree.witness (-169 / 192) true)))
            (Tree.witness (-157 / 192) true))))
      (Tree.witness (-169 / 192) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-5 / 6) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (61 / 64) true)
                (Tree.witness (-29 / 32) true))
              (Tree.witness (181 / 192) true))
            (Tree.witness (-59 / 64) true))
          (Tree.witness (32 / 15) false)))
      (Tree.witness (-175 / 192) true)))

private theorem cover1RLRRRRR : Exterior true true false (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true true false (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 cover1RLRRRRRTree (by decide +kernel)


private theorem cover1RLRRRR : Exterior true true false (⟨(1 / 2), (1), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(1 / 2), (1), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover1RLRRRRL) (hr.symm ▸ cover1RLRRRRR)


private theorem cover1RLRRR : Exterior true true false (⟨(0), (1), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(0), (1 / 2), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(1 / 2), (1), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(0), (1), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover1RLRRRL) (hr.symm ▸ cover1RLRRRR)


private theorem cover1RLRR : Exterior true true false (⟨(0), (1), (-1), (0), (0), (1), (0), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (0), (1), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (0), (1), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(0), (1), (-1), (0), (0), (1), (0), (1), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover1RLRRL) (hr.symm ▸ cover1RLRRR)


private theorem cover1RLR : Exterior true true false (⟨(0), (1), (-1), (0), (0), (1), (-1), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (0), (1), (-1), (1), (-1), (1)⟩ : Box) 3 = (⟨(0), (1), (-1), (0), (0), (1), (-1), (0), (-1), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (0), (1), (-1), (1), (-1), (1)⟩ : Box) 3 = (⟨(0), (1), (-1), (0), (0), (1), (0), (1), (-1), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(0), (1), (-1), (0), (0), (1), (-1), (1), (-1), (1)⟩ : Box) 3 (hl.symm ▸ cover1RLRL) (hr.symm ▸ cover1RLRR)

public theorem cover1RLR_checked : Exterior true true false (⟨(0), (1), (-1), (0), (0), (1), (-1), (1), (-1), (1)⟩ : Box) := cover1RLR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (15679283 / 100000000) false)))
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
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (1 / 2), (65 / 128), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (1 / 2), (65 / 128), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRLTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRL_checked : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (1 / 2), (65 / 128), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRRLTree : Tree :=
  (Tree.witness (15679283 / 100000000) false)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (75 / 128), (19 / 32), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (75 / 128), (19 / 32), (1 / 4), (33 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRRRLLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (65 / 128), (131 / 256), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (65 / 128), (131 / 256), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRRRLLRLLTree : Tree :=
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
                    (Tree.witness (5 / 32) false))))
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
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-50000000 / 38852541) false)
                        (Tree.witness (15679283 / 100000000) false))
                      (Tree.split
                        (Tree.witness (192 / 41) true)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-1638027 / 6250000) true)
                            (Tree.split
                              (Tree.witness (192 / 41) true)
                              (Tree.witness (15679283 / 100000000) false)))
                          (Tree.witness (25000000 / 5300587) true))))
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.witness (192 / 41) true))
                        (Tree.witness (15679283 / 100000000) false)))))
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (25000000 / 5300587) true)))))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.witness (15679283 / 100000000) false))))))
          (Tree.witness (15679283 / 100000000) false))))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRRRLLRLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (75 / 128), (151 / 256), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (75 / 128), (151 / 256), (33 / 128), (67 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRRRLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRRRLLRLRTree : Tree :=
  (Tree.split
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
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (25000000 / 5300587) true)))))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.witness (15679283 / 100000000) false)))))
            (Tree.witness (-1638027 / 6250000) true)))))
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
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
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (15679283 / 100000000) false))))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-1638027 / 6250000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRRRLLRLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRRRLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRRRLLRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (75 / 128), (151 / 256), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (75 / 128), (151 / 256), (33 / 128), (17 / 64)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (75 / 128), (151 / 256), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (75 / 128), (151 / 256), (33 / 128), (17 / 64)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (75 / 128), (151 / 256), (33 / 128), (17 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRRRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRRRLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRRRLLRRTree : Tree :=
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
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (15679283 / 100000000) false))))
      (Tree.witness (15679283 / 100000000) false)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRRRLLRR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (151 / 256), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (151 / 256), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRRRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRRRLLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 3 = (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (75 / 128), (151 / 256), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 3 = (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (151 / 256), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRRRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRRRLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (65 / 128), (33 / 64), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (65 / 128), (33 / 64), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 2 = (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (65 / 128), (131 / 256), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (65 / 128), (33 / 64), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 2 = (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (65 / 128), (33 / 64), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (25000000 / 5300587) true)))
    (Tree.split
      (Tree.split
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
                    (Tree.witness (15679283 / 100000000) false)))))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.witness (15679283 / 100000000) false))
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
            (Tree.witness (25000000 / 5300587) true))))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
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
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.witness (5 / 32) false)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRRRLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (65 / 128), (33 / 64), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (65 / 128), (33 / 64), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRRRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 1 = (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (65 / 128), (33 / 64), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 1 = (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (65 / 128), (33 / 64), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (5 / 32) false)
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
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRRRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 0 = (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 0 = (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (75 / 128), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (75 / 128), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (75 / 128), (19 / 32), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (75 / 128), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (75 / 128), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRRR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRR_checked : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (75 / 128), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRR
private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (25000000 / 5300587) true))))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (25000000 / 5300587) true)))))
        (Tree.witness (15679283 / 100000000) false)))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (1 / 2), (33 / 64), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (1 / 2), (33 / 64), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLLTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLL_checked : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (1 / 2), (33 / 64), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLL
private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (1 / 2), (33 / 64), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (1 / 2), (33 / 64), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRLLLLTree : Tree :=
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
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.witness (-13 / 48) true)
                        (Tree.witness (-60607241 / 100000000) true)))
                    (Tree.witness (-59 / 96) true))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.witness (-13 / 48) true)
                        (Tree.witness (-60607241 / 100000000) true)))
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-60607241 / 100000000) true)))
                  (Tree.witness (-1638027 / 6250000) true))))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-13 / 48) true)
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
                          (Tree.witness (-59 / 96) true)
                          (Tree.split
                            (Tree.witness (-60607241 / 100000000) true)
                            (Tree.witness (-1638027 / 6250000) true)))))
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.witness (-13 / 48) true)
                        (Tree.witness (-60607241 / 100000000) true))))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-17 / 64) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (-119 / 192) true))))
                  (Tree.witness (-1638027 / 6250000) true))))))
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRLLLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRLLLRLTree : Tree :=
  (Tree.witness (192 / 41) true)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRLLLRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (33 / 64), (67 / 128), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (33 / 64), (67 / 128), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRLLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192 / 41) true)
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.witness (-59 / 96) true)
              (Tree.witness (32 / 7) true))))
        (Tree.witness (25000000 / 5300587) true)))
    (Tree.witness (25000000 / 5300587) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRLLLRRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (9 / 32), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (9 / 32), (19 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRLLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRLLLRRRLLLLTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 41) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRLLLRRRLLLL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (67 / 128), (135 / 256), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (67 / 128), (135 / 256), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRLLLRRRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRLLLRRRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-13 / 48) true)
                    (Tree.witness (-59 / 96) true))
                  (Tree.witness (-59 / 96) true))
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-13 / 48) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.witness (192 / 41) true)))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-17 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (32 / 7) true))
                  (Tree.split
                    (Tree.witness (-17 / 64) true)
                    (Tree.witness (-119 / 192) true)))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-17 / 64) true)
                      (Tree.witness (-59 / 96) true)))
                  (Tree.split
                    (Tree.witness (-17 / 64) true)
                    (Tree.witness (-59 / 96) true)))
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.witness (-59 / 96) true)
                (Tree.witness (192 / 41) true)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (192 / 41) true))
                  (Tree.witness (-59 / 96) true))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-17 / 64) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-119 / 192) true)))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-119 / 192) true)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.witness (-59 / 96) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.witness (-119 / 192) true)))))))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRLLLRRRLLLR : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRLLLRRRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRLLLRRRLLL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) 2 = (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (67 / 128), (135 / 256), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) 2 = (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRLLLRRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRLLLRRRLLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRLLLRRRLLRTree : Tree :=
  (Tree.witness (192 / 41) true)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRLLLRRRLLR : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-93 / 256), (-23 / 64), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-93 / 256), (-23 / 64), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRLLLRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRLLLRRRLL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) 1 = (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) 1 = (⟨(-11 / 64), (-43 / 256), (-93 / 256), (-23 / 64), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRLLLRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRLLLRRRLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRLLLRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.split
                  (Tree.witness (-59 / 96) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.witness (192 / 41) true))
            (Tree.witness (29 / 192) false))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.split
            (Tree.witness (-13 / 48) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (192 / 41) true))))
        (Tree.split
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
                (Tree.witness (-59 / 96) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-119 / 192) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (32 / 7) true)))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (-59 / 96) true))
          (Tree.witness (-13 / 48) true))))
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.witness (192 / 41) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (192 / 41) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRLLLRRRLR : Exterior false true false (⟨(-43 / 256), (-21 / 128), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-43 / 256), (-21 / 128), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRLLLRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRLLLRRRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) 0 = (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) 0 = (⟨(-43 / 256), (-21 / 128), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRLLLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRLLLRRRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRLLLRRRRTree : Tree :=
  (Tree.witness (-13 / 48) true)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRLLLRRRR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (37 / 128), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (37 / 128), (19 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRLLLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRLLLRRR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 4 = (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 4 = (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (37 / 128), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRLLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRLLLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRLLLRR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 3 = (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 3 = (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRLLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRLLLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 2 = (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (33 / 64), (67 / 128), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 2 = (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRLLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 1 = (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 1 = (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRLLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRLLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-13 / 48) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-13 / 48) true)
                    (Tree.witness (-59 / 96) true))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-13 / 48) true)
                    (Tree.witness (29 / 192) false))
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true)))))
          (Tree.split
            (Tree.witness (-13 / 48) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-13 / 48) true)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true)))))
          (Tree.witness (29 / 192) false))
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRLLRL : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-3 / 8), (-47 / 128), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-3 / 8), (-47 / 128), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192 / 41) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-13 / 48) true)))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-53 / 192) true)
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.witness (-60607241 / 100000000) true)))))
            (Tree.witness (192 / 41) true))
          (Tree.witness (-59 / 96) true))
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.split
            (Tree.witness (-53 / 192) true)
            (Tree.witness (25000000 / 5300587) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (29 / 192) false)
                  (Tree.witness (-13 / 48) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-119 / 192) true))
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.witness (-13 / 48) true)
                        (Tree.witness (-60607241 / 100000000) true)))
                    (Tree.witness (29 / 192) false)))))
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (7 / 48) false)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (32 / 7) true))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-13 / 48) true)
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.split
                  (Tree.witness (-119 / 192) true)
                  (Tree.witness (-1638027 / 6250000) true)))))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRLLRR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-47 / 128), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-47 / 128), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRLLR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-21 / 128), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 1 = (⟨(-21 / 128), (-5 / 32), (-3 / 8), (-47 / 128), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-21 / 128), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 1 = (⟨(-21 / 128), (-5 / 32), (-47 / 128), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-21 / 128), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRLL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 0 = (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 0 = (⟨(-21 / 128), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (19 / 64), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (19 / 64), (5 / 16)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (9 / 32), (5 / 16)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (9 / 32), (5 / 16)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (9 / 32), (5 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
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
                  (Tree.witness (29 / 192) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-17 / 64) true)))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRLLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.witness (29 / 192) false)
          (Tree.witness (192 / 41) true)))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRLLRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (33 / 64), (67 / 128), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (33 / 64), (67 / 128), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRLLRRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (192 / 41) true))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-17 / 64) true)
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.witness (29 / 192) false)))))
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
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRLLRRLLLLL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (67 / 128), (135 / 256), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (67 / 128), (135 / 256), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRLLRRLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRLLRRLLLLRLLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-119 / 192) true)
                  (Tree.witness (-1638027 / 6250000) true)))))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.witness (-119 / 192) true))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-119 / 192) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-17 / 64) true))))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.witness (-59 / 96) true))))
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRLLRRLLLLRLLLL : Exterior false true false (⟨(-11 / 64), (-87 / 512), (-47 / 128), (-187 / 512), (135 / 256), (17 / 32), (39 / 64), (157 / 256), (9 / 32), (73 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-87 / 512), (-47 / 128), (-187 / 512), (135 / 256), (17 / 32), (39 / 64), (157 / 256), (9 / 32), (73 / 256)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRLLRRLLLLRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRLLRRLLLLRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (32 / 7) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.witness (-17 / 64) true)))
            (Tree.witness (192 / 41) true))
          (Tree.witness (29 / 192) false))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.split
                  (Tree.witness (-119 / 192) true)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-119 / 192) true))
            (Tree.witness (-119 / 192) true))
          (Tree.witness (-119 / 192) true))
        (Tree.split
          (Tree.witness (-17 / 64) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (192 / 41) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-119 / 192) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-59 / 96) true)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.split
                (Tree.witness (-59 / 96) true)
                (Tree.split
                  (Tree.witness (-119 / 192) true)
                  (Tree.witness (-17 / 64) true))))
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.witness (-119 / 192) true)))
          (Tree.witness (-59 / 96) true))
        (Tree.split
          (Tree.witness (-17 / 64) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.witness (-17 / 64) true))))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRLLRRLLLLRLLLR : Exterior false true false (⟨(-11 / 64), (-87 / 512), (-187 / 512), (-93 / 256), (135 / 256), (17 / 32), (39 / 64), (157 / 256), (9 / 32), (73 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-87 / 512), (-187 / 512), (-93 / 256), (135 / 256), (17 / 32), (39 / 64), (157 / 256), (9 / 32), (73 / 256)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRLLRRLLLLRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRLLRRLLLLRLLL : Exterior false true false (⟨(-11 / 64), (-87 / 512), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (39 / 64), (157 / 256), (9 / 32), (73 / 256)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-87 / 512), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (39 / 64), (157 / 256), (9 / 32), (73 / 256)⟩ : Box) 1 = (⟨(-11 / 64), (-87 / 512), (-47 / 128), (-187 / 512), (135 / 256), (17 / 32), (39 / 64), (157 / 256), (9 / 32), (73 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-87 / 512), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (39 / 64), (157 / 256), (9 / 32), (73 / 256)⟩ : Box) 1 = (⟨(-11 / 64), (-87 / 512), (-187 / 512), (-93 / 256), (135 / 256), (17 / 32), (39 / 64), (157 / 256), (9 / 32), (73 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-87 / 512), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (39 / 64), (157 / 256), (9 / 32), (73 / 256)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRLLRRLLLLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRLLRRLLLLRLLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRLLRRLLLLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (29 / 192) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (-17 / 64) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.witness (-119 / 192) true))
            (Tree.witness (-119 / 192) true))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (29 / 192) false)
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (29 / 192) false)
                (Tree.witness (-119 / 192) true))
              (Tree.witness (-119 / 192) true))
            (Tree.witness (-119 / 192) true))
          (Tree.witness (-17 / 64) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-59 / 96) true))
            (Tree.witness (-119 / 192) true)))
        (Tree.split
          (Tree.witness (-119 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.witness (-119 / 192) true)))
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.witness (-119 / 192) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRLLRRLLLLRLLR : Exterior false true false (⟨(-87 / 512), (-43 / 256), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (39 / 64), (157 / 256), (9 / 32), (73 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-87 / 512), (-43 / 256), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (39 / 64), (157 / 256), (9 / 32), (73 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRLLRRLLLLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRLLRRLLLLRLL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (39 / 64), (157 / 256), (9 / 32), (73 / 256)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (39 / 64), (157 / 256), (9 / 32), (73 / 256)⟩ : Box) 0 = (⟨(-11 / 64), (-87 / 512), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (39 / 64), (157 / 256), (9 / 32), (73 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (39 / 64), (157 / 256), (9 / 32), (73 / 256)⟩ : Box) 0 = (⟨(-87 / 512), (-43 / 256), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (39 / 64), (157 / 256), (9 / 32), (73 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (39 / 64), (157 / 256), (9 / 32), (73 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRLLRRLLLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRLLRRLLLLRLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRLLRRLLLLRLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRLLRRLLLLRLR : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (39 / 64), (157 / 256), (73 / 256), (37 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (39 / 64), (157 / 256), (73 / 256), (37 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRLLRRLLLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRLLRRLLLLRL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (39 / 64), (157 / 256), (9 / 32), (37 / 128)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (39 / 64), (157 / 256), (9 / 32), (37 / 128)⟩ : Box) 4 = (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (39 / 64), (157 / 256), (9 / 32), (73 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (39 / 64), (157 / 256), (9 / 32), (37 / 128)⟩ : Box) 4 = (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (39 / 64), (157 / 256), (73 / 256), (37 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (39 / 64), (157 / 256), (9 / 32), (37 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRLLRRLLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRLLRRLLLLRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRLLRRLLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (29 / 192) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (29 / 192) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (29 / 192) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-119 / 192) true)
                        (Tree.witness (-17 / 64) true))
                      (Tree.witness (29 / 192) false)))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-119 / 192) true)
                        (Tree.witness (32 / 7) true))
                      (Tree.witness (29 / 192) false))
                    (Tree.witness (-119 / 192) true)))
                (Tree.witness (29 / 192) false))
              (Tree.witness (-17 / 64) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true)))))
      (Tree.witness (29 / 192) false))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRLLRRLLLLRR : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (157 / 256), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (157 / 256), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRLLRRLLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRLLRRLLLLR : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 3 = (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (39 / 64), (157 / 256), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 3 = (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (157 / 256), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRLLRRLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRLLRRLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRLLRRLLLL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 2 = (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (67 / 128), (135 / 256), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 2 = (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRLLRRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRLLRRLLLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRLLRRLLLRTree : Tree :=
  (Tree.split
    (Tree.witness (32 / 7) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.witness (-119 / 192) true)
                  (Tree.witness (192 / 41) true))))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.witness (-119 / 192) true))
            (Tree.witness (-119 / 192) true)))
        (Tree.witness (192 / 41) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (32 / 7) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-119 / 192) true)
                  (Tree.witness (32 / 7) true))
                (Tree.split
                  (Tree.witness (29 / 192) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-17 / 64) true)
                        (Tree.split
                          (Tree.witness (32 / 7) true)
                          (Tree.split
                            (Tree.witness (29 / 192) false)
                            (Tree.witness (-1638027 / 6250000) true))))
                      (Tree.witness (32 / 7) true))
                    (Tree.witness (29 / 192) false)))))
            (Tree.witness (32 / 7) true))
          (Tree.split
            (Tree.split
              (Tree.witness (29 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (29 / 192) false)
                        (Tree.witness (-119 / 192) true))
                      (Tree.witness (-119 / 192) true))
                    (Tree.witness (-119 / 192) true)))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.split
              (Tree.witness (29 / 192) false)
              (Tree.witness (-5 / 8) true))))
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-17 / 64) true)
                    (Tree.witness (29 / 192) false))
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.witness (192 / 41) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRLLRRLLLR : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-93 / 256), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-93 / 256), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRLLRRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRLLRRLLL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 1 = (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 1 = (⟨(-11 / 64), (-43 / 256), (-93 / 256), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRLLRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRLLRRLLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRLLRRLLRTree : Tree :=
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
            (Tree.split
              (Tree.split
                (Tree.witness (29 / 192) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.split
                (Tree.witness (29 / 192) false)
                (Tree.witness (-119 / 192) true)))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-13 / 48) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (32 / 7) true)
        (Tree.witness (29 / 192) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-119 / 192) true)
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.split
                  (Tree.witness (-119 / 192) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.witness (192 / 41) true))))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (29 / 192) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (29 / 192) false)))
              (Tree.witness (32 / 7) true))
            (Tree.witness (29 / 192) false))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRLLRRLLR : Exterior false true false (⟨(-43 / 256), (-21 / 128), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-43 / 256), (-21 / 128), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRLLRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRLLRRLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 0 = (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 0 = (⟨(-43 / 256), (-21 / 128), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRLLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRLLRRLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRLLRRLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRLLRRLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (37 / 128), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (37 / 128), (19 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRLLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRLLRRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (9 / 32), (19 / 64)⟩ : Box) 4 = (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (9 / 32), (19 / 64)⟩ : Box) 4 = (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (37 / 128), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (9 / 32), (19 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRLLRRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRLLRRRTree : Tree :=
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
              (Tree.witness (29 / 192) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (29 / 192) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-17 / 64) true))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (29 / 192) false)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (32 / 7) true))
                      (Tree.witness (15679283 / 100000000) false))))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (32 / 7) true))
                (Tree.split
                  (Tree.witness (-17 / 64) true)
                  (Tree.split
                    (Tree.witness (29 / 192) false)
                    (Tree.split
                      (Tree.witness (32 / 7) true)
                      (Tree.witness (29 / 192) false))))))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-17 / 64) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (15679283 / 100000000) false))))
                (Tree.witness (15679283 / 100000000) false))))))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRLLRRR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (79 / 128), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (79 / 128), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRLLRR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 3 = (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 3 = (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (79 / 128), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRLLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 2 = (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (33 / 64), (67 / 128), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 2 = (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 1 = (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 1 = (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (7 / 48) false)))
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
              (Tree.witness (29 / 192) false)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (-59 / 96) true)
                  (Tree.witness (15679283 / 100000000) false))))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-13 / 48) true)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (192 / 41) true)))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-13 / 48) true)
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (-1638027 / 6250000) true)))))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (7 / 48) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (7 / 48) false))))))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (-17 / 64) true)
            (Tree.witness (15679283 / 100000000) false))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRLR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 0 = (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 0 = (⟨(-21 / 128), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 2 = (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (1 / 2), (33 / 64), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 2 = (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRRLTree : Tree :=
  (Tree.witness (25000000 / 5300587) true)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (1 / 2), (33 / 64), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (1 / 2), (33 / 64), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-119 / 192) true)
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.witness (25000000 / 5300587) true)))
    (Tree.witness (25000000 / 5300587) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRRRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (9 / 32), (5 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (192 / 41) true)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (192 / 41) true))))
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (32 / 7) true)
                          (Tree.witness (15679283 / 100000000) false))
                        (Tree.witness (192 / 41) true))
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.split
                          (Tree.witness (32 / 7) true)
                          (Tree.witness (29 / 192) false)))))
                  (Tree.witness (192 / 41) true))
                (Tree.split
                  (Tree.witness (29 / 192) false)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.witness (-5 / 8) true)
                      (Tree.witness (15679283 / 100000000) false)))))
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.split
                      (Tree.witness (192 / 41) true)
                      (Tree.split
                        (Tree.witness (29 / 192) false)
                        (Tree.witness (-1638027 / 6250000) true))))
                  (Tree.witness (25000000 / 5300587) true))))))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (7 / 48) false)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.split
                      (Tree.witness (192 / 41) true)
                      (Tree.witness (29 / 192) false)))
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (29 / 192) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-13 / 48) true))
                      (Tree.witness (7 / 48) false)))
                  (Tree.witness (192 / 41) true))
                (Tree.witness (15679283 / 100000000) false)))))
        (Tree.witness (32 / 7) true)))
    (Tree.witness (32 / 7) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRRRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (33 / 64), (17 / 32), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (33 / 64), (17 / 32), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (33 / 64), (17 / 32), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (33 / 64), (17 / 32), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 2 = (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (1 / 2), (33 / 64), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 2 = (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (33 / 64), (17 / 32), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 1 = (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 1 = (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRRR)

public theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRR_checked : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRR

end CFM.Six.PhaseCover
