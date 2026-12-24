module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover5LLLRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (61 / 192) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (71 / 192) false)
                (Tree.witness (48 / 19) false))
              (Tree.witness (17 / 48) false))
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 3) false)
                (Tree.witness (64 / 27) false))
              (Tree.witness (-3 / 32) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (12 / 5) false)
              (Tree.split
                (Tree.witness (29 / 96) false)
                (Tree.split
                  (Tree.witness (64 / 27) false)
                  (Tree.split
                    (Tree.witness (65 / 192) false)
                    (Tree.witness (192 / 83) false)))))
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 7) true)
                (Tree.witness (192 / 19) true))
              (Tree.split
                (Tree.witness (17 / 64) false)
                (Tree.split
                  (Tree.witness (192 / 85) false)
                  (Tree.split
                    (Tree.witness (19 / 64) false)
                    (Tree.witness (64 / 29) false)))))))
        (Tree.split
          (Tree.witness (71 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (65 / 192) false)
                (Tree.witness (64 / 25) false))
              (Tree.witness (21 / 64) false))
            (Tree.split
              (Tree.split
                (Tree.witness (53 / 192) false)
                (Tree.witness (12 / 5) false))
              (Tree.witness (53 / 192) false))))))
    (Tree.split
      (Tree.witness (15 / 64) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-11 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1 / 12) true)
                (Tree.split
                  (Tree.witness (-7 / 64) true)
                  (Tree.witness (53 / 192) false)))
              (Tree.witness (-11 / 96) true))
            (Tree.witness (-19 / 192) true)))
        (Tree.witness (47 / 192) false))))

private theorem cover5LLLRLRLL : Exterior false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 cover5LLLRLRLLTree (by decide +kernel)

private def cover5LLLRLRLRLLTree : Tree :=
  (Tree.witness (25 / 96) false)

private theorem cover5LLLRLRLRLL : Exterior false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 0 cover5LLLRLRLRLLTree (by decide +kernel)

private def cover5LLLRLRLRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (7 / 24) false)
        (Tree.split
          (Tree.witness (-11 / 96) true)
          (Tree.split
            (Tree.witness (-25 / 192) true)
            (Tree.witness (64 / 7) true))))
      (Tree.witness (-7 / 64) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (23 / 96) false)
                  (Tree.witness (-9 / 64) true))
                (Tree.witness (-11 / 96) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (23 / 96) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-7 / 48) true)
                      (Tree.witness (192 / 19) true))
                    (Tree.witness (49 / 192) false)))
                (Tree.witness (11 / 48) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 7) true)
                (Tree.witness (11 / 48) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (23 / 96) false)
                  (Tree.witness (32 / 3) true))
                (Tree.witness (43 / 192) false))))
          (Tree.witness (11 / 48) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-17 / 96) true)
            (Tree.witness (8) true))
          (Tree.split
            (Tree.witness (-1 / 6) true)
            (Tree.split
              (Tree.witness (192 / 23) true)
              (Tree.split
                (Tree.witness (64 / 7) true)
                (Tree.split
                  (Tree.witness (41 / 192) false)
                  (Tree.witness (-13 / 64) true)))))))
      (Tree.split
        (Tree.witness (41 / 192) false)
        (Tree.witness (-1 / 6) true))))

private theorem cover5LLLRLRLRLRLL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 cover5LLLRLRLRLRLLTree (by decide +kernel)

private def cover5LLLRLRLRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (32 / 3) true)
      (Tree.split
        (Tree.witness (15 / 64) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-13 / 96) true)
            (Tree.witness (48 / 5) true))
          (Tree.witness (7 / 24) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (12) true)
              (Tree.split
                (Tree.witness (64 / 5) true)
                (Tree.witness (11 / 48) false)))
            (Tree.witness (192 / 17) true))
          (Tree.split
            (Tree.witness (43 / 192) false)
            (Tree.split
              (Tree.witness (23 / 96) false)
              (Tree.split
                (Tree.witness (96 / 7) true)
                (Tree.witness (13 / 64) false)))))
        (Tree.witness (96 / 11) true))
      (Tree.split
        (Tree.witness (41 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-5 / 32) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (7 / 32) false)
                  (Tree.witness (-37 / 192) true))
                (Tree.witness (-11 / 64) true)))
            (Tree.split
              (Tree.witness (96 / 11) true)
              (Tree.split
                (Tree.witness (64 / 7) true)
                (Tree.split
                  (Tree.witness (19 / 96) false)
                  (Tree.witness (-17 / 96) true)))))
          (Tree.split
            (Tree.witness (43 / 192) false)
            (Tree.split
              (Tree.witness (23 / 96) false)
              (Tree.split
                (Tree.witness (8) true)
                (Tree.witness (3 / 16) false))))))))

private theorem cover5LLLRLRLRLRLR : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 cover5LLLRLRLRLRLRTree (by decide +kernel)


private theorem cover5LLLRLRLRLRL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 = (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 = (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 (hl.symm ▸ cover5LLLRLRLRLRLL) (hr.symm ▸ cover5LLLRLRLRLRLR)

private def cover5LLLRLRLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (11 / 48) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (59 / 192) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (11 / 48) false)
                    (Tree.witness (-31 / 192) true))
                  (Tree.witness (-25 / 192) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (48 / 5) true)
                  (Tree.witness (1 / 4) false))
                (Tree.split
                  (Tree.witness (48 / 5) true)
                  (Tree.witness (15 / 64) false))))
            (Tree.witness (49 / 192) false)))
        (Tree.witness (43 / 192) false))
      (Tree.split
        (Tree.split
          (Tree.witness (13 / 64) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (7 / 32) false)
                    (Tree.witness (-3 / 16) true))
                  (Tree.witness (43 / 192) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (5 / 24) false)
                    (Tree.witness (-5 / 24) true))
                  (Tree.witness (41 / 192) false)))
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 11) true)
                  (Tree.witness (7 / 32) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (13 / 64) false)
                    (Tree.witness (-35 / 192) true))
                  (Tree.witness (5 / 24) false))))
            (Tree.witness (41 / 192) false)))
        (Tree.witness (13 / 64) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15 / 64) false)
          (Tree.split
            (Tree.witness (64 / 7) true)
            (Tree.split
              (Tree.witness (9 / 32) false)
              (Tree.witness (32 / 15) false))))
        (Tree.witness (11 / 48) false))
      (Tree.split
        (Tree.split
          (Tree.witness (19 / 96) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 19) true)
                  (Tree.witness (7 / 32) false))
                (Tree.split
                  (Tree.witness (96 / 11) true)
                  (Tree.witness (13 / 64) false)))
              (Tree.witness (192 / 23) true))
            (Tree.witness (5 / 24) false)))
        (Tree.witness (37 / 192) false))))

private theorem cover5LLLRLRLRLRR : Exterior false true false (⟨(-1 / 4), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 cover5LLLRLRLRLRRTree (by decide +kernel)


private theorem cover5LLLRLRLRLR : Exterior false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 = (⟨(-1 / 2), (-1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 = (⟨(-1 / 4), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 (hl.symm ▸ cover5LLLRLRLRLRL) (hr.symm ▸ cover5LLLRLRLRLRR)


private theorem cover5LLLRLRLRL : Exterior false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover5LLLRLRLRLL) (hr.symm ▸ cover5LLLRLRLRLR)

private def cover5LLLRLRLRRTree : Tree :=
  (Tree.witness (11 / 48) false)

private theorem cover5LLLRLRLRR : Exterior false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) 4 cover5LLLRLRLRRTree (by decide +kernel)


private theorem cover5LLLRLRLR : Exterior false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover5LLLRLRLRL) (hr.symm ▸ cover5LLLRLRLRR)


private theorem cover5LLLRLRL : Exterior false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover5LLLRLRLL) (hr.symm ▸ cover5LLLRLRLR)

private def cover5LLLRLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (64) true)
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.split
            (Tree.witness (192 / 5) true)
            (Tree.witness (17 / 64) false)))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 13) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (192 / 13) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (64 / 27) false)))
          (Tree.split
            (Tree.witness (16) true)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 11) true)
                (Tree.witness (29 / 96) false))
              (Tree.witness (192 / 85) false))))
        (Tree.witness (96 / 7) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 41) false)
            (Tree.witness (-137 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 5) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (64 / 7) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (32 / 15) false)
                (Tree.witness (-131 / 192) true)))))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (16) true)
            (Tree.witness (-23 / 32) true))))))

private theorem cover5LLLRLRRLL : Exterior false true false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) 4 cover5LLLRLRRLLTree (by decide +kernel)

private def cover5LLLRLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (1 / 4) false)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (13 / 48) false)))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-67 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-47 / 64) true)
                    (Tree.split
                      (Tree.witness (96 / 41) false)
                      (Tree.witness (-139 / 192) true)))
                  (Tree.witness (-143 / 192) true))
                (Tree.witness (-143 / 192) true)))
            (Tree.witness (-137 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 4) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-7 / 64) true)
                  (Tree.witness (32 / 15) false))
                (Tree.split
                  (Tree.witness (25 / 96) false)
                  (Tree.witness (-67 / 96) true))))
            (Tree.witness (-3 / 32) true)))
        (Tree.split
          (Tree.witness (-143 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-45 / 64) true)
              (Tree.witness (192 / 19) true))
            (Tree.witness (-139 / 192) true))))
      (Tree.witness (-17 / 24) true)))

private theorem cover5LLLRLRRLR : Exterior false true false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) 4 cover5LLLRLRRLRTree (by decide +kernel)


private theorem cover5LLLRLRRL : Exterior false true false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover5LLLRLRRLL) (hr.symm ▸ cover5LLLRLRRLR)

private def cover5LLLRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-13 / 24) true)
              (Tree.witness (64 / 3) true))
            (Tree.witness (47 / 192) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-53 / 96) true)
              (Tree.split
                (Tree.witness (12) true)
                (Tree.split
                  (Tree.witness (11 / 48) false)
                  (Tree.witness (-113 / 192) true))))
            (Tree.witness (15 / 64) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (48) true)
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.split
            (Tree.witness (-109 / 192) true)
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.witness (-55 / 96) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 13) true)
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 7) true)
                (Tree.witness (47 / 192) false))
              (Tree.witness (192 / 19) true)))
          (Tree.split
            (Tree.witness (192 / 17) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (43 / 192) false)
                  (Tree.witness (32 / 3) true))
                (Tree.witness (41 / 192) false))
              (Tree.witness (8) true))))
        (Tree.witness (192 / 17) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 13) true)
                (Tree.witness (1 / 4) false))
              (Tree.witness (192 / 19) true))
            (Tree.split
              (Tree.witness (7 / 32) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (25 / 96) false)
                  (Tree.witness (192 / 19) true))
                (Tree.witness (1 / 4) false))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (41 / 192) false)
                  (Tree.witness (64 / 5) true))
                (Tree.witness (19 / 96) false))
              (Tree.witness (192 / 23) true))
            (Tree.split
              (Tree.witness (37 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (5 / 24) false)
                  (Tree.witness (96 / 11) true))
                (Tree.witness (3 / 16) false)))))
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 7) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (192 / 19) true)))
          (Tree.split
            (Tree.witness (192 / 17) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (96 / 11) true)))))))

private theorem cover5LLLRLRRRL : Exterior false true false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) 4 cover5LLLRLRRRLTree (by decide +kernel)

private def cover5LLLRLRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (47 / 192) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (7 / 32) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-25 / 192) true)
                  (Tree.witness (48 / 5) true))
                (Tree.witness (47 / 192) false)))
            (Tree.witness (-7 / 64) true))
          (Tree.split
            (Tree.split
              (Tree.witness (19 / 96) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (41 / 192) false)
                  (Tree.split
                    (Tree.witness (64 / 7) true)
                    (Tree.split
                      (Tree.witness (64 / 7) true)
                      (Tree.witness (3 / 16) false))))
                (Tree.witness (19 / 96) false)))
            (Tree.witness (35 / 192) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 3) true)
            (Tree.split
              (Tree.witness (11 / 48) false)
              (Tree.split
                (Tree.witness (48 / 5) true)
                (Tree.split
                  (Tree.witness (41 / 192) false)
                  (Tree.witness (-145 / 192) true)))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (41 / 192) false)
                  (Tree.witness (12) true))
                (Tree.witness (-2 / 3) true))
              (Tree.witness (96 / 11) true))
            (Tree.split
              (Tree.witness (19 / 96) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (13 / 64) false)
                  (Tree.witness (64 / 7) true))
                (Tree.witness (13 / 64) false))))))
      (Tree.split
        (Tree.witness (5 / 24) false)
        (Tree.split
          (Tree.witness (-137 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (37 / 192) false)
                  (Tree.witness (-23 / 32) true))
                (Tree.witness (-139 / 192) true)))
            (Tree.witness (11 / 64) false))))))

private theorem cover5LLLRLRRRR : Exterior false true false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) 4 cover5LLLRLRRRRTree (by decide +kernel)


private theorem cover5LLLRLRRR : Exterior false true false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover5LLLRLRRRL) (hr.symm ▸ cover5LLLRLRRRR)


private theorem cover5LLLRLRR : Exterior false true false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover5LLLRLRRL) (hr.symm ▸ cover5LLLRLRRR)


private theorem cover5LLLRLR : Exterior false true false (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover5LLLRLRL) (hr.symm ▸ cover5LLLRLRR)

public theorem cover5LLLRLR_checked : Exterior false true false (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := cover5LLLRLR
private def cover5LLRRRRRLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (6) true)
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 17) true)
            (Tree.split
              (Tree.witness (64 / 11) true)
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (25000000 / 5300587) true))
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
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (25000000 / 5300587) true)))))

private theorem cover5LLRRRRRLRLRRL : Exterior false true false (⟨(-1 / 4), (0), (-1 / 4), (0), (0), (1 / 4), (1 / 2), (1), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (0), (-1 / 4), (0), (0), (1 / 4), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 3 cover5LLRRRRRLRLRRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 11) true)
            (Tree.split
              (Tree.witness (1 / 6) false)
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-131 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.split
                        (Tree.witness (-65 / 96) true)
                        (Tree.witness (25000000 / 5300587) true))))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (24 / 5) true)
                    (Tree.witness (-65 / 96) true))
                  (Tree.witness (25000000 / 5300587) true))))))
        (Tree.witness (192 / 37) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-65 / 96) true))
        (Tree.witness (-45 / 64) true)))
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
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
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (25000000 / 5300587) true))))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (7 / 64) false)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (32 / 7) true))))
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRLRLRRRL : Exterior false true false (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (0), (1 / 2)⟩ : Box) 4 cover5LLRRRRRLRLRRRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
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
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (25000000 / 5300587) true)))))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false)))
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
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-23 / 32) true))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (-143 / 192) true))))))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.witness (-3 / 4) true)))

private theorem cover5LLRRRRRLRLRRRRL : Exterior false true false (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 4)⟩ : Box) 0 cover5LLRRRRRLRLRRRRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.witness (13 / 96) false)))
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (7 / 48) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (32 / 7) true))
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (25 / 192) false))
            (Tree.split
              (Tree.witness (192 / 43) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.split
                    (Tree.witness (192 / 43) true)
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-1638027 / 6250000) true))))
                (Tree.witness (25000000 / 5300587) true))))))
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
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
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (192 / 41) true))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.witness (192 / 43) true)
              (Tree.split
                (Tree.witness (7 / 64) false)
                (Tree.witness (192 / 41) true))))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (11 / 96) false)
                (Tree.witness (192 / 43) true))
              (Tree.witness (15679283 / 100000000) false)))))
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (-23 / 32) true)
            (Tree.witness (25000000 / 5300587) true))))))

private theorem cover5LLRRRRRLRLRRRRR : Exterior false true false (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) 0 cover5LLRRRRRLRLRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRRRR : Exterior false true false (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLRLRRRRL) (hr.symm ▸ cover5LLRRRRRLRLRRRRR)


private theorem cover5LLRRRRRLRLRRR : Exterior false true false (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 4), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 4), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 4), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 4), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLRLRRRL) (hr.symm ▸ cover5LLRRRRRLRLRRRR)


private theorem cover5LLRRRRRLRLRR : Exterior false true false (⟨(-1 / 4), (0), (-1 / 4), (0), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1 / 4), (0), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 4), (0), (-1 / 4), (0), (0), (1 / 4), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1 / 4), (0), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 4), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (0), (-1 / 4), (0), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLRLRRL) (hr.symm ▸ cover5LLRRRRRLRLRRR)

public theorem cover5LLRRRRRLRLRR_checked : Exterior false true false (⟨(-1 / 4), (0), (-1 / 4), (0), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := cover5LLRRRRRLRLRR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLRLLLTree : Tree :=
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
                      (Tree.witness (-29 / 48) true)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.witness (-60607241 / 100000000) true))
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
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-17 / 64) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-17 / 64) true)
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

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLRLLL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (33 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLRLLRLTree : Tree :=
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
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLRLLRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLRLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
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
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.split
      (Tree.split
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
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (-17 / 64) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLRLLRRL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (65 / 256), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (65 / 256), (33 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLRLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLRLLRRRTree : Tree :=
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
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLRLLRRR : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (65 / 256), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-89 / 512), (-11 / 64), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (65 / 256), (33 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLRLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLRLLRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (65 / 256), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (65 / 256), (33 / 128)⟩ : Box) 0 = (⟨(-45 / 256), (-89 / 512), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (65 / 256), (33 / 128)⟩ : Box) 0 = (⟨(-89 / 512), (-11 / 64), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (65 / 256), (33 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLRLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLRLLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 4 = (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 4 = (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLRLL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 3 = (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 3 = (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLRLRTree : Tree :=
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
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-17 / 64) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLRLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-99 / 256), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-99 / 256), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 2 = (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-99 / 256), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 2 = (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-99 / 256), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLRRTree : Tree :=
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
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-60607241 / 100000000) true)))))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 1 = (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-99 / 256), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 1 = (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLRR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLR_checked : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRRLLLLTree : Tree :=
  (Tree.witness (-60607241 / 100000000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRRLLLL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRRLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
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
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.split
              (Tree.witness (192 / 41) true)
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
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true)))))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (-17 / 64) true))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (-17 / 64) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRRLLLRLL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-49 / 128), (-195 / 512), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-49 / 128), (-195 / 512), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRRLLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRRLLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (-17 / 64) true)
            (Tree.witness (25000000 / 5300587) true)))))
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
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRRLLLRLR : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-195 / 512), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-195 / 512), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRRLLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRRLLLRL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-89 / 512), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) 1 = (⟨(-45 / 256), (-89 / 512), (-49 / 128), (-195 / 512), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-89 / 512), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) 1 = (⟨(-45 / 256), (-89 / 512), (-195 / 512), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-89 / 512), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRRLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRRLLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRRLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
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
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRRLLLRR : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-89 / 512), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRRLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRRLLLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) 0 = (⟨(-45 / 256), (-89 / 512), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) 0 = (⟨(-89 / 512), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRRLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRRLLL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (17 / 64)⟩ : Box) 4 = (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (17 / 64)⟩ : Box) 4 = (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (17 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRRLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRRLLRLTree : Tree :=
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
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRRLLRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRRLLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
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
                (Tree.witness (5 / 32) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (5 / 32) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (5 / 32) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRRLLRRLLL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRRLLRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRRLLRRLLRTree : Tree :=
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
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-17 / 64) true))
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
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-39 / 64) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (15679283 / 100000000) false))))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRRLLRRLLR : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-49 / 128), (-195 / 512), (265 / 512), (133 / 256), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-49 / 128), (-195 / 512), (265 / 512), (133 / 256), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRRLLRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRRLLRRLL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-49 / 128), (-195 / 512), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-89 / 512), (-49 / 128), (-195 / 512), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 2 = (⟨(-45 / 256), (-89 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-89 / 512), (-49 / 128), (-195 / 512), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 2 = (⟨(-45 / 256), (-89 / 512), (-49 / 128), (-195 / 512), (265 / 512), (133 / 256), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-89 / 512), (-49 / 128), (-195 / 512), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRRLLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRRLLRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRRLLRRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (192 / 41) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-60607241 / 100000000) true)))))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-39 / 64) true))
      (Tree.witness (-60607241 / 100000000) true))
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
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRRLLRRLRLL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (67 / 256), (17 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRRLLRRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRRLLRRLRLRTree : Tree :=
  (Tree.split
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
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (5 / 32) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (192 / 41) true))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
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
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-1638027 / 6250000) true)))))
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRRLLRRLRLR : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRRLLRRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRRLLRRLRL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-89 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 3 = (⟨(-45 / 256), (-89 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-89 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 3 = (⟨(-45 / 256), (-89 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-89 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRRLLRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRRLLRRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRRLLRRLRRTree : Tree :=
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
                (Tree.witness (-39 / 64) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-60607241 / 100000000) true)))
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
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-17 / 64) true)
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
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-39 / 64) true)))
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

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRRLLRRLRR : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRRLLRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRRLLRRLR : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-195 / 512), (-97 / 256), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-89 / 512), (-195 / 512), (-97 / 256), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 2 = (⟨(-45 / 256), (-89 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-89 / 512), (-195 / 512), (-97 / 256), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 2 = (⟨(-45 / 256), (-89 / 512), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-89 / 512), (-195 / 512), (-97 / 256), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRRLLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRRLLRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRRLLRRL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-89 / 512), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 1 = (⟨(-45 / 256), (-89 / 512), (-49 / 128), (-195 / 512), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-89 / 512), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 1 = (⟨(-45 / 256), (-89 / 512), (-195 / 512), (-97 / 256), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-89 / 512), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRRLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRRLLRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRRLLRRRTree : Tree :=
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
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-39 / 64) true))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (15679283 / 100000000) false)))))
    (Tree.split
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
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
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
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (15679283 / 100000000) false))))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRRLLRRR : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-89 / 512), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRRLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRRLLRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 0 = (⟨(-45 / 256), (-89 / 512), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 0 = (⟨(-89 / 512), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRRLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRRLLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 4 = (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 4 = (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRRLL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 3 = (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 3 = (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRRLRTree : Tree :=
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
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))))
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
                  (Tree.witness (-60607241 / 100000000) true)))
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
                        (Tree.witness (-17 / 64) true))
                      (Tree.witness (-60607241 / 100000000) true)))
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true)))))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRRLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 2 = (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 2 = (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRRRTree : Tree :=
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
                  (Tree.witness (192 / 41) true)))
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
                            (Tree.witness (192 / 41) true)))
                        (Tree.witness (-60607241 / 100000000) true))
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-60607241 / 100000000) true)))))
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-39 / 64) true))))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 1 = (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 1 = (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRRR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRR_checked : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRR
private def cover5LLRRRRRRRLRRRTree : Tree :=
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
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-192 / 145) false))
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-192 / 143) false)
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 35) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-11 / 16) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-32 / 23) false)
                  (Tree.witness (-71 / 96) true))))
            (Tree.witness (-35 / 48) true)))
        (Tree.witness (-45 / 64) true))))

private theorem cover5LLRRRRRRRLRRR : Exterior false true false (⟨(-1 / 4), (0), (-1 / 4), (0), (3 / 4), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (0), (-1 / 4), (0), (3 / 4), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 3 cover5LLRRRRRRRLRRRTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRRR_checked : Exterior false true false (⟨(-1 / 4), (0), (-1 / 4), (0), (3 / 4), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := cover5LLRRRRRRRLRRR
private def cover5LRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192 / 13) true)
      (Tree.split
        (Tree.witness (83 / 96) false)
        (Tree.split
          (Tree.split
            (Tree.witness (191 / 192) false)
            (Tree.split
              (Tree.witness (-103 / 192) true)
              (Tree.witness (29 / 32) false)))
          (Tree.witness (32 / 3) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (83 / 96) false)
        (Tree.split
          (Tree.split
            (Tree.witness (191 / 192) false)
            (Tree.split
              (Tree.witness (192 / 17) true)
              (Tree.witness (31 / 32) false)))
          (Tree.witness (12) true)))
      (Tree.witness (41 / 48) false)))

private theorem cover5LRRLLL : Exterior false true false (⟨(-1), (-1 / 2), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1), (-1 / 2), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 cover5LRRLLLTree (by decide +kernel)

private def cover5LRRLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (48) true)
          (Tree.split
            (Tree.witness (64) true)
            (Tree.witness (43 / 48) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 5) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-17 / 32) true)
                (Tree.split
                  (Tree.witness (192 / 7) true)
                  (Tree.witness (-31 / 64) true)))
              (Tree.witness (-17 / 32) true)))
          (Tree.split
            (Tree.witness (-24 / 7) false)
            (Tree.split
              (Tree.witness (11 / 12) false)
              (Tree.split
                (Tree.witness (-33 / 64) true)
                (Tree.split
                  (Tree.witness (89 / 96) false)
                  (Tree.witness (-48 / 13) false)))))))
      (Tree.split
        (Tree.witness (192 / 13) true)
        (Tree.split
          (Tree.split
            (Tree.witness (16) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 5) true)
                  (Tree.split
                    (Tree.witness (-37 / 96) true)
                    (Tree.split
                      (Tree.witness (96 / 5) true)
                      (Tree.witness (27 / 32) false))))
                (Tree.split
                  (Tree.witness (32 / 3) true)
                  (Tree.witness (7 / 96) false)))
              (Tree.split
                (Tree.witness (192 / 13) true)
                (Tree.witness (192 / 19) true))))
          (Tree.split
            (Tree.witness (192 / 13) true)
            (Tree.split
              (Tree.split
                (Tree.witness (161 / 192) false)
                (Tree.witness (77 / 96) false))
              (Tree.witness (192 / 17) true))))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 7) true)
            (Tree.witness (-25 / 48) true))
          (Tree.witness (32 / 3) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (24) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-113 / 192) true))
          (Tree.split
            (Tree.witness (-4) false)
            (Tree.witness (-17 / 32) true))))
      (Tree.witness (192 / 19) true)))

private theorem cover5LRRLLRLL : Exterior false true false (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 cover5LRRLLRLLTree (by decide +kernel)

private def cover5LRRLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (11 / 12) false)
        (Tree.split
          (Tree.witness (-9 / 16) true)
          (Tree.witness (173 / 192) false)))
      (Tree.split
        (Tree.witness (53 / 64) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (163 / 192) false)
                (Tree.split
                  (Tree.witness (49 / 64) false)
                  (Tree.witness (-3 / 8) true)))
              (Tree.witness (-79 / 192) true))
            (Tree.split
              (Tree.witness (25 / 32) false)
              (Tree.witness (-47 / 96) true)))
          (Tree.witness (13 / 16) false))))
    (Tree.split
      (Tree.witness (-35 / 64) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 3) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-115 / 192) true)
                (Tree.witness (192 / 19) true))
              (Tree.witness (-115 / 192) true)))
          (Tree.witness (64 / 7) true))
        (Tree.split
          (Tree.witness (-47 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-35 / 64) true)
                (Tree.witness (48 / 5) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (64 / 7) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (149 / 192) false))
              (Tree.witness (-60607241 / 100000000) true)))))))

private theorem cover5LRRLLRLR : Exterior false true false (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) 3 cover5LRRLLRLRTree (by decide +kernel)


private theorem cover5LRRLLRL : Exterior false true false (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover5LRRLLRLL) (hr.symm ▸ cover5LRRLLRLR)

private def cover5LRRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (11 / 12) false)
          (Tree.witness (-192 / 53) false))
        (Tree.split
          (Tree.witness (157 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (12) true)
              (Tree.witness (13 / 16) false))
            (Tree.split
              (Tree.witness (-192 / 47) false)
              (Tree.witness (73 / 96) false)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 47) false)
              (Tree.split
                (Tree.witness (173 / 192) false)
                (Tree.witness (192 / 25) true)))
            (Tree.split
              (Tree.witness (-192 / 49) false)
              (Tree.witness (11 / 12) false)))
          (Tree.witness (-192 / 47) false))
        (Tree.split
          (Tree.witness (32 / 3) true)
          (Tree.witness (-64 / 13) false))))
    (Tree.split
      (Tree.witness (79 / 96) false)
      (Tree.split
        (Tree.split
          (Tree.witness (57 / 64) false)
          (Tree.split
            (Tree.witness (-107 / 192) true)
            (Tree.witness (59 / 64) false)))
        (Tree.split
          (Tree.witness (53 / 64) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (13 / 16) false)
                (Tree.split
                  (Tree.witness (-37 / 64) true)
                  (Tree.witness (192 / 23) true)))
              (Tree.split
                (Tree.witness (145 / 192) false)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (19 / 24) false))))
            (Tree.split
              (Tree.witness (-192 / 37) false)
              (Tree.witness (149 / 192) false)))))))

private theorem cover5LRRLLRR : Exterior false true false (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 cover5LRRLLRRTree (by decide +kernel)


private theorem cover5LRRLLR : Exterior false true false (⟨(-1 / 2), (0), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (0), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover5LRRLLRL) (hr.symm ▸ cover5LRRLLRR)


private theorem cover5LRRLL : Exterior false true false (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(-1 / 2), (0), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover5LRRLLL) (hr.symm ▸ cover5LRRLLR)

private def cover5LRRLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (12) true)
            (Tree.split
              (Tree.split
                (Tree.witness (12) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (192 / 25) true)))
          (Tree.witness (64 / 9) true))
        (Tree.split
          (Tree.split
            (Tree.witness (12) true)
            (Tree.split
              (Tree.split
                (Tree.witness (12) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (64 / 7) true)))
          (Tree.witness (96 / 11) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (192 / 23) true))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (192 / 29) true)
                (Tree.witness (-65 / 192) true)))))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (-21 / 64) true)))))
    (Tree.split
      (Tree.witness (48 / 5) true)
      (Tree.split
        (Tree.witness (32 / 17) false)
        (Tree.split
          (Tree.witness (192 / 103) false)
          (Tree.witness (25000000 / 5300587) true)))))

private theorem cover5LRRLRLLL : Exterior false true false (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 cover5LRRLRLLLTree (by decide +kernel)

private def cover5LRRLRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (35 / 48) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (139 / 192) false))
                (Tree.witness (-65 / 192) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (12) true)
                    (Tree.witness (35 / 48) false))
                  (Tree.witness (35 / 48) false))
                (Tree.witness (145 / 192) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-11 / 32) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (3 / 4) false)
                      (Tree.witness (96 / 11) true))
                    (Tree.witness (17 / 24) false)))
                (Tree.split
                  (Tree.witness (-71 / 192) true)
                  (Tree.split
                    (Tree.witness (8) true)
                    (Tree.witness (11 / 16) false))))))
          (Tree.witness (17 / 24) false))
        (Tree.witness (17 / 24) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (47 / 64) false)
            (Tree.split
              (Tree.witness (47 / 64) false)
              (Tree.witness (-17 / 48) true)))
          (Tree.witness (133 / 192) false))
        (Tree.witness (67 / 96) false)))
    (Tree.split
      (Tree.split
        (Tree.witness (-71 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (143 / 192) false)
              (Tree.witness (-35 / 96) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-65 / 192) true)
                    (Tree.witness (5 / 16) true))
                  (Tree.witness (45 / 64) false))
                (Tree.split
                  (Tree.witness (-23 / 64) true)
                  (Tree.witness (65 / 96) false)))
              (Tree.witness (-35 / 96) true)))
          (Tree.split
            (Tree.witness (29 / 96) true)
            (Tree.split
              (Tree.witness (59 / 192) true)
              (Tree.witness (-35 / 96) true)))))
      (Tree.split
        (Tree.witness (-37 / 96) true)
        (Tree.split
          (Tree.witness (-17 / 48) true)
          (Tree.witness (65 / 96) false)))))

private theorem cover5LRRLRLLRL : Exterior false true false (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 cover5LRRLRLLRLTree (by decide +kernel)

private def cover5LRRLRLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 17) true)
            (Tree.split
              (Tree.witness (192 / 97) false)
              (Tree.witness (48 / 7) true)))
          (Tree.witness (8) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (48 / 5) true)
                  (Tree.witness (35 / 48) false))
                (Tree.witness (139 / 192) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 19) true)
                  (Tree.witness (23 / 32) false))
                (Tree.witness (137 / 192) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 31) false)
                  (Tree.split
                    (Tree.witness (133 / 192) false)
                    (Tree.witness (48 / 23) false)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (133 / 192) false)
                    (Tree.witness (192 / 25) true))
                  (Tree.witness (133 / 192) false)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (67 / 96) false)
                      (Tree.witness (-79 / 192) true))
                    (Tree.witness (32 / 5) true))
                  (Tree.split
                    (Tree.witness (65 / 96) false)
                    (Tree.split
                      (Tree.witness (67 / 96) false)
                      (Tree.witness (-79 / 192) true))))
                (Tree.split
                  (Tree.witness (64 / 9) true)
                  (Tree.witness (65 / 96) false)))))
          (Tree.split
            (Tree.witness (192 / 23) true)
            (Tree.witness (32 / 17) false))))
      (Tree.split
        (Tree.witness (96 / 11) true)
        (Tree.split
          (Tree.witness (45 / 64) false)
          (Tree.witness (192 / 25) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 25) true)
        (Tree.split
          (Tree.split
            (Tree.witness (35 / 48) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-77 / 192) true)
                (Tree.witness (133 / 192) false))
              (Tree.split
                (Tree.witness (-85 / 192) true)
                (Tree.witness (65 / 96) false))))
          (Tree.witness (48 / 7) true)))
      (Tree.witness (96 / 13) true)))

private theorem cover5LRRLRLLRRL : Exterior false true false (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 0 cover5LRRLRLLRRLTree (by decide +kernel)

private def cover5LRRLRLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (32 / 17) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 103) false)
              (Tree.split
                (Tree.witness (-41 / 96) true)
                (Tree.split
                  (Tree.witness (-37 / 96) true)
                  (Tree.split
                    (Tree.witness (-13 / 32) true)
                    (Tree.witness (192 / 101) false)))))
            (Tree.witness (-27 / 64) true))
          (Tree.witness (48 / 25) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (6) true)
            (Tree.witness (12 / 7) false))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (19 / 64) true)
                    (Tree.witness (6) true))
                  (Tree.witness (11 / 16) false))
                (Tree.witness (7 / 24) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (2 / 3) false)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (21 / 32) false))
                (Tree.witness (31 / 48) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 109) false)
                (Tree.witness (17 / 64) true))
              (Tree.split
                (Tree.witness (-79 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-37 / 96) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (17 / 64) true)))))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (192 / 107) false)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-19 / 48) true)
          (Tree.witness (192 / 103) false))
        (Tree.split
          (Tree.witness (-27 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 17) false)
              (Tree.split
                (Tree.witness (-91 / 192) true)
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (-85 / 192) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-73 / 192) true))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.witness (131 / 192) false)
            (Tree.witness (-77 / 192) true))
          (Tree.witness (25000000 / 5300587) true)))))

private theorem cover5LRRLRLLRRR : Exterior false true false (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) :=
  check_sound false true false (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 0 cover5LRRLRLLRRRTree (by decide +kernel)


private theorem cover5LRRLRLLRR : Exterior false true false (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover5LRRLRLLRRL) (hr.symm ▸ cover5LRRLRLLRRR)


private theorem cover5LRRLRLLR : Exterior false true false (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover5LRRLRLLRL) (hr.symm ▸ cover5LRRLRLLRR)


private theorem cover5LRRLRLL : Exterior false true false (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover5LRRLRLLL) (hr.symm ▸ cover5LRRLRLLR)

private def cover5LRRLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 29) true)
          (Tree.witness (131 / 192) false))
        (Tree.witness (17 / 24) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.witness (137 / 192) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 113) false)
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.split
                        (Tree.witness (-31 / 96) true)
                        (Tree.witness (25000000 / 5300587) true))))
                  (Tree.witness (25000000 / 5300587) true)))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (6) true)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.witness (131 / 192) false))
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (11 / 16) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (43 / 64) false))))
    (Tree.witness (25000000 / 5300587) true))

private theorem cover5LRRLRLRL : Exterior false true false (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 cover5LRRLRLRLTree (by decide +kernel)

private def cover5LRRLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (65 / 96) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (133 / 192) false)
              (Tree.split
                (Tree.witness (21 / 32) false)
                (Tree.split
                  (Tree.witness (53 / 192) true)
                  (Tree.witness (43 / 64) false))))
            (Tree.witness (53 / 192) true))
          (Tree.witness (31 / 48) false))
        (Tree.witness (2 / 3) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 31) true)
          (Tree.witness (45 / 64) false))
        (Tree.witness (192 / 31) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 113) false)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (21 / 32) false)
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (41 / 64) false)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (127 / 192) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (59 / 96) false)
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (29 / 48) false))))))

private theorem cover5LRRLRLRR : Exterior false true false (⟨(-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) 3 cover5LRRLRLRRTree (by decide +kernel)


private theorem cover5LRRLRLR : Exterior false true false (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover5LRRLRLRL) (hr.symm ▸ cover5LRRLRLRR)


private theorem cover5LRRLRL : Exterior false true false (⟨(-1), (-1 / 2), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (-1 / 2), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover5LRRLRLL) (hr.symm ▸ cover5LRRLRLR)

private def cover5LRRLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 7) true)
            (Tree.split
              (Tree.witness (-5 / 16) true)
              (Tree.witness (96 / 13) true)))
          (Tree.witness (64 / 9) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 7) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (8) true))
            (Tree.split
              (Tree.witness (-67 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 7) true)
                  (Tree.witness (11 / 192) false))
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.witness (192 / 25) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (71 / 96) false)
                  (Tree.witness (7 / 96) false))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (192 / 29) true)))))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.witness (48 / 7) true)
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
            (Tree.witness (192 / 35) true)
            (Tree.witness (-37 / 96) true))
          (Tree.witness (25000000 / 5300587) true)))))

private theorem cover5LRRLRRLL : Exterior false true false (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 cover5LRRLRRLLTree (by decide +kernel)

private def cover5LRRLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-65 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (35 / 48) false)
                  (Tree.witness (-73 / 192) true))
                (Tree.witness (-19 / 48) true)))
            (Tree.witness (133 / 192) false))
          (Tree.witness (133 / 192) false))
        (Tree.split
          (Tree.witness (-73 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (23 / 32) false)
              (Tree.split
                (Tree.witness (47 / 64) false)
                (Tree.witness (-71 / 192) true)))
            (Tree.witness (11 / 16) false))))
      (Tree.witness (-73 / 192) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 5) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (139 / 192) false)
                  (Tree.witness (-15 / 32) true))
                (Tree.witness (-7 / 16) true))
              (Tree.witness (32 / 5) true)))
          (Tree.witness (192 / 29) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-83 / 192) true)
              (Tree.witness (192 / 31) true))
            (Tree.witness (-23 / 48) true))
          (Tree.split
            (Tree.witness (32 / 5) true)
            (Tree.split
              (Tree.split
                (Tree.witness (35 / 48) false)
                (Tree.split
                  (Tree.witness (127 / 192) false)
                  (Tree.witness (-83 / 192) true)))
              (Tree.witness (32 / 5) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-19 / 48) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-25 / 64) true)
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.split
          (Tree.witness (-89 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-27 / 64) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-85 / 192) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-47 / 96) true))))))))

private theorem cover5LRRLRRLR : Exterior false true false (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) 3 cover5LRRLRRLRTree (by decide +kernel)


private theorem cover5LRRLRRL : Exterior false true false (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover5LRRLRRLL) (hr.symm ▸ cover5LRRLRRLR)

private def cover5LRRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (17 / 24) false)
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 9) true)
              (Tree.split
                (Tree.witness (45 / 64) false)
                (Tree.witness (192 / 29) true)))
            (Tree.witness (133 / 192) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-21 / 64) true))
            (Tree.witness (125 / 192) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (-17 / 48) true))
            (Tree.split
              (Tree.witness (192 / 43) true)
              (Tree.witness (-21 / 64) true)))))
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
      (Tree.split
        (Tree.witness (131 / 192) false)
        (Tree.split
          (Tree.witness (125 / 192) false)
          (Tree.split
            (Tree.witness (-71 / 192) true)
            (Tree.witness (121 / 192) false))))
      (Tree.split
        (Tree.split
          (Tree.witness (6) true)
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 5) true)
              (Tree.split
                (Tree.witness (2 / 3) false)
                (Tree.witness (32 / 5) true)))
            (Tree.split
              (Tree.witness (6) true)
              (Tree.witness (43 / 64) false))))
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (59 / 96) false)
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (115 / 192) false)))))))

private theorem cover5LRRLRRR : Exterior false true false (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 cover5LRRLRRRTree (by decide +kernel)


private theorem cover5LRRLRR : Exterior false true false (⟨(-1 / 2), (0), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (0), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover5LRRLRRL) (hr.symm ▸ cover5LRRLRRR)


private theorem cover5LRRLR : Exterior false true false (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(-1 / 2), (0), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover5LRRLRL) (hr.symm ▸ cover5LRRLRR)


private theorem cover5LRRL : Exterior false true false (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover5LRRLL) (hr.symm ▸ cover5LRRLR)

public theorem cover5LRRL_checked : Exterior false true false (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (-1), (1)⟩ : Box) := cover5LRRL

end CFM.Six.PhaseCover
