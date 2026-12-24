module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover0RLRLLRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (35 / 64) false)
          (Tree.witness (-23 / 64) true))
        (Tree.witness (33 / 64) false))
      (Tree.witness (33 / 64) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-71 / 192) true)
            (Tree.witness (-5 / 192) false))
          (Tree.witness (-37 / 96) true))
        (Tree.split
          (Tree.witness (9 / 16) false)
          (Tree.witness (-79 / 192) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (13 / 24) false)
            (Tree.split
              (Tree.witness (103 / 192) false)
              (Tree.split
                (Tree.witness (-1 / 48) false)
                (Tree.witness (96 / 85) true))))
          (Tree.split
            (Tree.witness (-71 / 192) true)
            (Tree.split
              (Tree.witness (25 / 48) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-5 / 192) false)
                    (Tree.witness (-25 / 64) true))
                  (Tree.witness (-3 / 8) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-17 / 48) true)
                      (Tree.split
                        (Tree.witness (17 / 32) false)
                        (Tree.witness (-1 / 96) false)))
                    (Tree.witness (-35 / 96) true))
                  (Tree.witness (25 / 48) false))))))
        (Tree.witness (101 / 192) false))))

private theorem cover0RLRLLRLLLLL : Exterior true true true (⟨(1 / 2), (3 / 4), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true true true (⟨(1 / 2), (3 / 4), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 1 cover0RLRLLRLLLLLTree (by decide +kernel)

private def cover0RLRLLRLLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (35 / 64) false)
            (Tree.witness (-1 / 64) false))
          (Tree.split
            (Tree.witness (55 / 96) false)
            (Tree.witness (-1 / 48) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-71 / 192) true)
              (Tree.witness (33 / 64) false))
            (Tree.split
              (Tree.witness (-37 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (13 / 24) false)
                  (Tree.witness (-35 / 96) true))
                (Tree.witness (33 / 64) false))))
          (Tree.split
            (Tree.split
              (Tree.witness (-3 / 64) false)
              (Tree.witness (4) false))
            (Tree.split
              (Tree.witness (-11 / 192) false)
              (Tree.witness (192 / 55) false)))))
      (Tree.split
        (Tree.witness (53 / 96) false)
        (Tree.split
          (Tree.witness (25 / 48) false)
          (Tree.split
            (Tree.witness (25 / 48) false)
            (Tree.witness (-1 / 24) false)))))
    (Tree.split
      (Tree.split
        (Tree.witness (6 / 5) true)
        (Tree.split
          (Tree.witness (25 / 48) false)
          (Tree.witness (32 / 9) false)))
      (Tree.witness (33 / 64) false)))

private theorem cover0RLRLLRLLLLRL : Exterior true true true (⟨(3 / 4), (1), (-1), (-3 / 4), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true true true (⟨(3 / 4), (1), (-1), (-3 / 4), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 2 cover0RLRLLRLLLLRLTree (by decide +kernel)

private def cover0RLRLLRLLLLRRTree : Tree :=
  (Tree.split
    (Tree.witness (-1 / 32) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 55) true)
            (Tree.split
              (Tree.witness (-1 / 32) false)
              (Tree.witness (96 / 31) false)))
          (Tree.witness (96 / 29) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (13 / 24) false)
                    (Tree.witness (192 / 53) false))
                  (Tree.split
                    (Tree.witness (-17 / 48) true)
                    (Tree.witness (96 / 25) false)))
                (Tree.witness (101 / 192) false))
              (Tree.split
                (Tree.witness (96 / 29) false)
                (Tree.witness (33 / 64) false)))
            (Tree.split
              (Tree.witness (-7 / 192) false)
              (Tree.split
                (Tree.witness (-192 / 179) true)
                (Tree.split
                  (Tree.witness (32 / 11) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (49 / 96) false)
                      (Tree.split
                        (Tree.witness (-71 / 192) true)
                        (Tree.split
                          (Tree.witness (-24 / 23) true)
                          (Tree.witness (49 / 96) false))))
                    (Tree.witness (16 / 5) false))))))
          (Tree.witness (192 / 59) false)))
      (Tree.split
        (Tree.witness (96 / 83) true)
        (Tree.split
          (Tree.split
            (Tree.witness (97 / 192) false)
            (Tree.split
              (Tree.witness (-3 / 64) false)
              (Tree.witness (25 / 48) false)))
          (Tree.split
            (Tree.witness (25 / 48) false)
            (Tree.split
              (Tree.witness (-11 / 192) false)
              (Tree.witness (192 / 67) false)))))))

private theorem cover0RLRLLRLLLLRR : Exterior true true true (⟨(3 / 4), (1), (-3 / 4), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true true true (⟨(3 / 4), (1), (-3 / 4), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 2 cover0RLRLLRLLLLRRTree (by decide +kernel)


private theorem cover0RLRLLRLLLLR : Exterior true true true (⟨(3 / 4), (1), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(3 / 4), (1), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(3 / 4), (1), (-1), (-3 / 4), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(3 / 4), (1), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(3 / 4), (1), (-3 / 4), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(3 / 4), (1), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 1 (hl.symm ▸ cover0RLRLLRLLLLRL) (hr.symm ▸ cover0RLRLLRLLLLRR)


private theorem cover0RLRLLRLLLL : Exterior true true true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(1 / 2), (3 / 4), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(3 / 4), (1), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 0 (hl.symm ▸ cover0RLRLLRLLLLL) (hr.symm ▸ cover0RLRLLRLLLLR)

private def cover0RLRLLRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-79 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.witness (31 / 64) false)
            (Tree.witness (-77 / 192) true))
          (Tree.witness (-73 / 192) true)))
      (Tree.witness (-37 / 96) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (32 / 7) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-79 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-41 / 96) true)
                  (Tree.witness (31 / 64) false))
                (Tree.witness (-77 / 192) true)))
            (Tree.witness (25000000 / 5300587) false)))
        (Tree.split
          (Tree.witness (24 / 7) false)
          (Tree.split
            (Tree.witness (31 / 64) false)
            (Tree.witness (32 / 9) false))))
      (Tree.split
        (Tree.witness (-73 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-71 / 192) true)
                  (Tree.split
                    (Tree.witness (48 / 13) false)
                    (Tree.split
                      (Tree.witness (95 / 192) false)
                      (Tree.witness (-25 / 64) true))))
                (Tree.split
                  (Tree.witness (-37 / 96) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-3 / 8) true)
                        (Tree.witness (-192 / 175) true))
                      (Tree.witness (-37 / 96) true))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-19 / 48) true)
                        (Tree.witness (192 / 59) false))
                      (Tree.witness (-13 / 32) true)))))
              (Tree.witness (192 / 55) false))
            (Tree.witness (48 / 11) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (47 / 96) false)
                (Tree.witness (-25 / 64) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 9) false)
                    (Tree.witness (31 / 64) false))
                  (Tree.split
                    (Tree.witness (24 / 7) false)
                    (Tree.witness (15 / 32) false)))
                (Tree.split
                  (Tree.witness (-1 / 16) false)
                  (Tree.split
                    (Tree.witness (16 / 5) false)
                    (Tree.split
                      (Tree.witness (1 / 2) false)
                      (Tree.witness (-79 / 192) true))))))
            (Tree.witness (-79 / 192) true))))))

private theorem cover0RLRLLRLLLR : Exterior true true true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true true true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 0 cover0RLRLLRLLLRTree (by decide +kernel)


private theorem cover0RLRLLRLLL : Exterior true true true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover0RLRLLRLLLL) (hr.symm ▸ cover0RLRLLRLLLR)

private def cover0RLRLLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (25 / 48) false)
      (Tree.split
        (Tree.witness (33 / 64) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (13 / 24) false)
                (Tree.split
                  (Tree.witness (103 / 192) false)
                  (Tree.witness (-5 / 96) false)))
              (Tree.split
                (Tree.witness (17 / 32) false)
                (Tree.split
                  (Tree.witness (25 / 48) false)
                  (Tree.witness (-1 / 12) false))))
            (Tree.witness (101 / 192) false))
          (Tree.witness (25 / 48) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (11 / 24) false)
        (Tree.split
          (Tree.witness (-47 / 96) true)
          (Tree.witness (29 / 64) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (31 / 64) false)
              (Tree.witness (-23 / 48) true))
            (Tree.witness (43 / 96) false))
          (Tree.witness (43 / 96) false))
        (Tree.split
          (Tree.witness (-29 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (31 / 64) false)
              (Tree.witness (-29 / 64) true))
            (Tree.witness (85 / 192) false))))))

private theorem cover0RLRLLRLLR : Exterior true true true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) :=
  check_sound true true true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 cover0RLRLLRLLRTree (by decide +kernel)


private theorem cover0RLRLLRLL : Exterior true true true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover0RLRLLRLLL) (hr.symm ▸ cover0RLRLLRLLR)

private def cover0RLRLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (49 / 96) false)
            (Tree.witness (16 / 15) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 57) true)
                (Tree.split
                  (Tree.witness (-23 / 64) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (97 / 192) false)
                      (Tree.witness (-64 / 61) true))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-192 / 187) true)
                        (Tree.witness (101 / 192) false))
                      (Tree.witness (-192 / 185) true)))))
              (Tree.witness (103 / 192) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-32 / 31) true)
                (Tree.witness (-192 / 181) true))
              (Tree.witness (31 / 32) true))))
        (Tree.split
          (Tree.witness (32 / 29) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 21) false)
                (Tree.witness (-192 / 179) true))
              (Tree.witness (187 / 192) true))
            (Tree.split
              (Tree.witness (-64 / 63) true)
              (Tree.witness (15 / 16) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (29 / 64) false)
          (Tree.split
            (Tree.witness (-71 / 192) true)
            (Tree.witness (-71 / 192) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 169) true)
                (Tree.witness (96 / 23) false))
              (Tree.witness (11 / 24) false))
            (Tree.split
              (Tree.witness (-96 / 85) true)
              (Tree.witness (29 / 64) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 167) true)
                (Tree.witness (96 / 29) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (89 / 192) false)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (95 / 192) false)
                          (Tree.witness (-13 / 32) true))
                        (Tree.witness (89 / 192) false))
                      (Tree.split
                        (Tree.witness (-192 / 169) true)
                        (Tree.witness (11 / 24) false))))
                  (Tree.witness (192 / 67) false))
                (Tree.split
                  (Tree.witness (-13 / 32) true)
                  (Tree.witness (96 / 31) false))))
            (Tree.split
              (Tree.witness (-192 / 169) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (11 / 24) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-192 / 175) true)
                        (Tree.witness (11 / 24) false))
                      (Tree.witness (-64 / 57) true)))
                  (Tree.witness (-192 / 169) true))
                (Tree.split
                  (Tree.witness (-19 / 48) true)
                  (Tree.witness (-96 / 79) true))))))))
    (Tree.split
      (Tree.witness (91 / 96) true)
      (Tree.witness (11 / 24) false)))

private theorem cover0RLRLLRLR : Exterior true true true (⟨(1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true true true (⟨(1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) 3 cover0RLRLLRLRTree (by decide +kernel)


private theorem cover0RLRLLRL : Exterior true true true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover0RLRLLRLL) (hr.symm ▸ cover0RLRLLRLR)

public theorem cover0RLRLLRL_checked : Exterior true true true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := cover0RLRLLRL
private def cover5LLRRRRRLRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (17 / 96) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-47 / 192) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 29) true)
              (Tree.witness (31 / 192) false))
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-1 / 4) true)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 103) false)
              (Tree.witness (-11 / 48) true))
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-23 / 96) true)))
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
        (Tree.witness (-11 / 48) true)
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRLRLRLL : Exterior false true false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 2), (1), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 3 cover5LLRRRRRLRLRLLTree (by decide +kernel)

public theorem cover5LLRRRRRLRLRLL_checked : Exterior false true false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := cover5LLRRRRRLRLRLL
private def cover5LLRRRRRLRLRLRLLLLRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 19) true)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))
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

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (3 / 8), (7 / 16), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (3 / 8), (7 / 16), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 3 cover5LLRRRRRLRLRLRLLLLRLRRRLTree (by decide +kernel)

public theorem cover5LLRRRRRLRLRLRLLLLRLRRRL_checked : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (3 / 8), (7 / 16), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) := cover5LLRRRRRLRLRLRLLLLRLRRRL
private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (96 / 19) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (64 / 13) true))))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (96 / 19) true)))
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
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
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (25000000 / 5300587) true)))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (7 / 16), (15 / 32), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (7 / 16), (15 / 32), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) 3 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRLTree (by decide +kernel)

public theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRL_checked : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (7 / 16), (15 / 32), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) := cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRL
private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRLLLTree : Tree :=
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
                  (Tree.split
                    (Tree.witness (-192 / 73) true)
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (24 / 5) true)
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.witness (15679283 / 100000000) false))))
          (Tree.witness (15679283 / 100000000) false)))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) true)
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-50000000 / 18699419) true)))
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) true)
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.witness (-50000000 / 18699419) true)))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (31 / 192) false)
                        (Tree.witness (-50000000 / 18699419) true))
                      (Tree.split
                        (Tree.witness (24 / 5) true)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (31 / 192) false)
                            (Tree.witness (25000000 / 5300587) true))
                          (Tree.witness (31 / 192) false))))))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) true)
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-50000000 / 18699419) true)))
                    (Tree.witness (15679283 / 100000000) false))))
              (Tree.witness (-50000000 / 18699419) true)))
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
                        (Tree.split
                          (Tree.split
                            (Tree.witness (15679283 / 100000000) false)
                            (Tree.split
                              (Tree.witness (-192 / 73) true)
                              (Tree.witness (15679283 / 100000000) false)))
                          (Tree.witness (15679283 / 100000000) false))
                        (Tree.witness (-50000000 / 18699419) true)))
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.witness (15679283 / 100000000) false))))))
      (Tree.witness (15679283 / 100000000) false)))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRLLL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (7 / 32), (15 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (7 / 32), (15 / 64)⟩ : Box) 2 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRLLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.witness (15679283 / 100000000) false)))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRLLRL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (31 / 64), (63 / 128), (35 / 64), (9 / 16), (7 / 32), (15 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (31 / 64), (63 / 128), (35 / 64), (9 / 16), (7 / 32), (15 / 64)⟩ : Box) 3 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRLLRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRLLRRLTree : Tree :=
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
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (15679283 / 100000000) false)))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (24 / 5) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (24 / 5) true)
                      (Tree.witness (15679283 / 100000000) false)))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (15679283 / 100000000) false))))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (24 / 5) true)
                    (Tree.witness (-50000000 / 18699419) true))
                  (Tree.witness (24 / 5) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (24 / 5) true)
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (24 / 5) true)))
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.witness (24 / 5) true)
                    (Tree.split
                      (Tree.witness (-29 / 48) true)
                      (Tree.witness (-32 / 25) false))))
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-50000000 / 18699419) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (-60607241 / 100000000) true)))))))
        (Tree.split
          (Tree.witness (24 / 5) true)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-60607241 / 100000000) true))))))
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
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRLLRRL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (7 / 32), (15 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (7 / 32), (15 / 64)⟩ : Box) 4 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRLLRRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRLLRRRTree : Tree :=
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
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-50000000 / 38852541) false)))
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
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false))))
      (Tree.witness (15679283 / 100000000) false)))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRLLRRR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (71 / 128), (9 / 16), (7 / 32), (15 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (71 / 128), (9 / 16), (7 / 32), (15 / 64)⟩ : Box) 4 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRLLRR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (35 / 64), (9 / 16), (7 / 32), (15 / 64)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (35 / 64), (9 / 16), (7 / 32), (15 / 64)⟩ : Box) 3 = (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (35 / 64), (9 / 16), (7 / 32), (15 / 64)⟩ : Box) 3 = (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (71 / 128), (9 / 16), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (35 / 64), (9 / 16), (7 / 32), (15 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRLLRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRLLRRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRLLR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (7 / 32), (15 / 64)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (7 / 32), (15 / 64)⟩ : Box) 2 = (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (31 / 64), (63 / 128), (35 / 64), (9 / 16), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (7 / 32), (15 / 64)⟩ : Box) 2 = (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (35 / 64), (9 / 16), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (7 / 32), (15 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRLLRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRLLRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRLL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (7 / 32), (15 / 64)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (7 / 32), (15 / 64)⟩ : Box) 1 = (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (7 / 32), (15 / 64)⟩ : Box) 1 = (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (7 / 32), (15 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRLLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRLLR)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRLRTree : Tree :=
  (Tree.witness (15679283 / 100000000) false)

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (7 / 32), (15 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (7 / 32), (15 / 64)⟩ : Box) 1 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (7 / 32), (15 / 64)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (7 / 32), (15 / 64)⟩ : Box) 0 = (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (7 / 32), (15 / 64)⟩ : Box) 0 = (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (7 / 32), (15 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRLR)

public theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRL_checked : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (7 / 32), (15 / 64)⟩ : Box) := cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (-50000000 / 38852541) false))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.split
                      (Tree.witness (-50000000 / 38852541) false)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (25000000 / 5300587) true))))
                  (Tree.witness (-50000000 / 38852541) false))
                (Tree.witness (-50000000 / 18699419) true))))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.witness (-50000000 / 18699419) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-50000000 / 38852541) false))))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (25000000 / 5300587) true))))
              (Tree.witness (25000000 / 5300587) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.witness (-50000000 / 38852541) false))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLL : Exterior false true false (⟨(-3 / 16), (-47 / 256), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-47 / 256), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLLTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLL_checked : Exterior false true false (⟨(-3 / 16), (-47 / 256), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLRLTree : Tree :=
  (Tree.witness (15679283 / 100000000) false)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLRL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (591 / 1024), (37 / 64), (65 / 256), (261 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (591 / 1024), (37 / 64), (65 / 256), (261 / 1024)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLRRLLTree : Tree :=
  (Tree.split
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
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (15679283 / 100000000) false))))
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
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-50000000 / 38852541) false)))))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-50000000 / 38852541) false)))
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
                (Tree.witness (15679283 / 100000000) false))))))
      (Tree.witness (15679283 / 100000000) false)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLRRLL : Exterior false true false (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-789 / 2048), (131 / 256), (525 / 1024), (591 / 1024), (37 / 64), (261 / 1024), (131 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-789 / 2048), (131 / 256), (525 / 1024), (591 / 1024), (37 / 64), (261 / 1024), (131 / 512)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.witness (15679283 / 100000000) false)))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.split
      (Tree.split
        (Tree.witness (5 / 32) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-50000000 / 38852541) false))
                      (Tree.witness (25000000 / 5300587) true))))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (15679283 / 100000000) false))))
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (-50000000 / 38852541) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (-192 / 149) false)
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.witness (15679283 / 100000000) false))))))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-50000000 / 38852541) false)))
          (Tree.witness (15679283 / 100000000) false)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLRRLR : Exterior false true false (⟨(-23 / 128), (-367 / 2048), (-789 / 2048), (-197 / 512), (131 / 256), (525 / 1024), (591 / 1024), (37 / 64), (261 / 1024), (131 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-367 / 2048), (-789 / 2048), (-197 / 512), (131 / 256), (525 / 1024), (591 / 1024), (37 / 64), (261 / 1024), (131 / 512)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLRRL : Exterior false true false (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (591 / 1024), (37 / 64), (261 / 1024), (131 / 512)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (591 / 1024), (37 / 64), (261 / 1024), (131 / 512)⟩ : Box) 1 = (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-789 / 2048), (131 / 256), (525 / 1024), (591 / 1024), (37 / 64), (261 / 1024), (131 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (591 / 1024), (37 / 64), (261 / 1024), (131 / 512)⟩ : Box) 1 = (⟨(-23 / 128), (-367 / 2048), (-789 / 2048), (-197 / 512), (131 / 256), (525 / 1024), (591 / 1024), (37 / 64), (261 / 1024), (131 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (591 / 1024), (37 / 64), (261 / 1024), (131 / 512)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLRRRTree : Tree :=
  (Tree.witness (15679283 / 100000000) false)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLRRR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (591 / 1024), (37 / 64), (261 / 1024), (131 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (591 / 1024), (37 / 64), (261 / 1024), (131 / 512)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLRR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (591 / 1024), (37 / 64), (261 / 1024), (131 / 512)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (591 / 1024), (37 / 64), (261 / 1024), (131 / 512)⟩ : Box) 0 = (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (591 / 1024), (37 / 64), (261 / 1024), (131 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (591 / 1024), (37 / 64), (261 / 1024), (131 / 512)⟩ : Box) 0 = (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (591 / 1024), (37 / 64), (261 / 1024), (131 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (591 / 1024), (37 / 64), (261 / 1024), (131 / 512)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (591 / 1024), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (591 / 1024), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) 4 = (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (591 / 1024), (37 / 64), (65 / 256), (261 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (591 / 1024), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) 4 = (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (591 / 1024), (37 / 64), (261 / 1024), (131 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (591 / 1024), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLRR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLR_checked : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (591 / 1024), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRLTree : Tree :=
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
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (15679283 / 100000000) false)
                            (Tree.witness (-1638027 / 6250000) true))
                          (Tree.witness (15679283 / 100000000) false))
                        (Tree.witness (-50000000 / 38852541) false)))
                    (Tree.witness (5 / 32) false))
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
                (Tree.witness (15679283 / 100000000) false)))))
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
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-192 / 149) false))
              (Tree.witness (-50000000 / 38852541) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-50000000 / 38852541) false))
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
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (15679283 / 100000000) false))))
              (Tree.witness (-192 / 149) false))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRLLLLLLTree : Tree :=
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
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.split
                        (Tree.witness (192 / 41) true)
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (-1638027 / 6250000) true)))))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRLLLLLL : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-785 / 2048), (263 / 512), (1053 / 2048), (297 / 512), (595 / 1024), (33 / 128), (265 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-785 / 2048), (263 / 512), (1053 / 2048), (297 / 512), (595 / 1024), (33 / 128), (265 / 1024)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRLLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRLLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (5 / 32) false))
            (Tree.witness (-50000000 / 38852541) false))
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
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (-1638027 / 6250000) true))
                        (Tree.witness (15679283 / 100000000) false))
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-60607241 / 100000000) true))))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.witness (15679283 / 100000000) false))))
            (Tree.witness (-50000000 / 38852541) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-39 / 64) true)))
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
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-1638027 / 6250000) true)))))))
    (Tree.split
      (Tree.witness (5 / 32) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-1638027 / 6250000) true)))))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (15679283 / 100000000) false)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRLLLLLR : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-785 / 2048), (1053 / 2048), (527 / 1024), (297 / 512), (595 / 1024), (33 / 128), (265 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-785 / 2048), (1053 / 2048), (527 / 1024), (297 / 512), (595 / 1024), (33 / 128), (265 / 1024)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRLLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRLLLLL : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-785 / 2048), (263 / 512), (527 / 1024), (297 / 512), (595 / 1024), (33 / 128), (265 / 1024)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-785 / 2048), (263 / 512), (527 / 1024), (297 / 512), (595 / 1024), (33 / 128), (265 / 1024)⟩ : Box) 2 = (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-785 / 2048), (263 / 512), (1053 / 2048), (297 / 512), (595 / 1024), (33 / 128), (265 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-785 / 2048), (263 / 512), (527 / 1024), (297 / 512), (595 / 1024), (33 / 128), (265 / 1024)⟩ : Box) 2 = (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-785 / 2048), (1053 / 2048), (527 / 1024), (297 / 512), (595 / 1024), (33 / 128), (265 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-785 / 2048), (263 / 512), (527 / 1024), (297 / 512), (595 / 1024), (33 / 128), (265 / 1024)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRLLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRLLLLRLTree : Tree :=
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
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (192 / 41) true))
              (Tree.witness (15679283 / 100000000) false)))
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
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRLLLLRL : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-785 / 2048), (-49 / 128), (263 / 512), (1053 / 2048), (297 / 512), (595 / 1024), (33 / 128), (265 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-365 / 2048), (-785 / 2048), (-49 / 128), (263 / 512), (1053 / 2048), (297 / 512), (595 / 1024), (33 / 128), (265 / 1024)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRLLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRLLLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (-192 / 149) false)
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (-50000000 / 38852541) false))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRLLLLRRLL : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-785 / 2048), (-49 / 128), (1053 / 2048), (527 / 1024), (297 / 512), (1189 / 2048), (33 / 128), (529 / 2048)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-365 / 2048), (-785 / 2048), (-49 / 128), (1053 / 2048), (527 / 1024), (297 / 512), (1189 / 2048), (33 / 128), (529 / 2048)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRLLLLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRLLLLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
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
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-192 / 149) false))
              (Tree.witness (192 / 41) true))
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
              (Tree.witness (192 / 41) true)))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (192 / 41) true))))
        (Tree.split
          (Tree.witness (-192 / 149) false)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-39 / 64) true)
                  (Tree.witness (-1638027 / 6250000) true))))))))
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.witness (192 / 41) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (25000000 / 5300587) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRLLLLRRLRL : Exterior false true false (⟨(-183 / 1024), (-731 / 4096), (-785 / 2048), (-49 / 128), (1053 / 2048), (527 / 1024), (297 / 512), (1189 / 2048), (529 / 2048), (265 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-731 / 4096), (-785 / 2048), (-49 / 128), (1053 / 2048), (527 / 1024), (297 / 512), (1189 / 2048), (529 / 2048), (265 / 1024)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRLLLLRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRLLLLRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (5 / 32) false)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (15679283 / 100000000) false))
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
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (-39 / 64) true)))))
    (Tree.split
      (Tree.witness (192 / 41) true)
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRLLLLRRLRR : Exterior false true false (⟨(-731 / 4096), (-365 / 2048), (-785 / 2048), (-49 / 128), (1053 / 2048), (527 / 1024), (297 / 512), (1189 / 2048), (529 / 2048), (265 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-731 / 4096), (-365 / 2048), (-785 / 2048), (-49 / 128), (1053 / 2048), (527 / 1024), (297 / 512), (1189 / 2048), (529 / 2048), (265 / 1024)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRLLLLRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRLLLLRRLR : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-785 / 2048), (-49 / 128), (1053 / 2048), (527 / 1024), (297 / 512), (1189 / 2048), (529 / 2048), (265 / 1024)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-365 / 2048), (-785 / 2048), (-49 / 128), (1053 / 2048), (527 / 1024), (297 / 512), (1189 / 2048), (529 / 2048), (265 / 1024)⟩ : Box) 0 = (⟨(-183 / 1024), (-731 / 4096), (-785 / 2048), (-49 / 128), (1053 / 2048), (527 / 1024), (297 / 512), (1189 / 2048), (529 / 2048), (265 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-365 / 2048), (-785 / 2048), (-49 / 128), (1053 / 2048), (527 / 1024), (297 / 512), (1189 / 2048), (529 / 2048), (265 / 1024)⟩ : Box) 0 = (⟨(-731 / 4096), (-365 / 2048), (-785 / 2048), (-49 / 128), (1053 / 2048), (527 / 1024), (297 / 512), (1189 / 2048), (529 / 2048), (265 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-365 / 2048), (-785 / 2048), (-49 / 128), (1053 / 2048), (527 / 1024), (297 / 512), (1189 / 2048), (529 / 2048), (265 / 1024)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRLLLLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRLLLLRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRLLLLRRL : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-785 / 2048), (-49 / 128), (1053 / 2048), (527 / 1024), (297 / 512), (1189 / 2048), (33 / 128), (265 / 1024)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-365 / 2048), (-785 / 2048), (-49 / 128), (1053 / 2048), (527 / 1024), (297 / 512), (1189 / 2048), (33 / 128), (265 / 1024)⟩ : Box) 4 = (⟨(-183 / 1024), (-365 / 2048), (-785 / 2048), (-49 / 128), (1053 / 2048), (527 / 1024), (297 / 512), (1189 / 2048), (33 / 128), (529 / 2048)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-365 / 2048), (-785 / 2048), (-49 / 128), (1053 / 2048), (527 / 1024), (297 / 512), (1189 / 2048), (33 / 128), (265 / 1024)⟩ : Box) 4 = (⟨(-183 / 1024), (-365 / 2048), (-785 / 2048), (-49 / 128), (1053 / 2048), (527 / 1024), (297 / 512), (1189 / 2048), (529 / 2048), (265 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-365 / 2048), (-785 / 2048), (-49 / 128), (1053 / 2048), (527 / 1024), (297 / 512), (1189 / 2048), (33 / 128), (265 / 1024)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRLLLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRLLLLRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRLLLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-50000000 / 38852541) false))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRLLLLRRRL : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-785 / 2048), (-49 / 128), (1053 / 2048), (527 / 1024), (1189 / 2048), (595 / 1024), (33 / 128), (529 / 2048)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-365 / 2048), (-785 / 2048), (-49 / 128), (1053 / 2048), (527 / 1024), (1189 / 2048), (595 / 1024), (33 / 128), (529 / 2048)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRLLLLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRLLLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.witness (-192 / 149) false)))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 149) false)
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (192 / 41) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.witness (-39 / 64) true))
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
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.witness (5 / 32) false))
                  (Tree.witness (-192 / 149) false))
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.witness (-60607241 / 100000000) true))))))))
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
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (5 / 32) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (192 / 41) true))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.witness (-39 / 64) true)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (5 / 32) false)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (15679283 / 100000000) false)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRLLLLRRRR : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-785 / 2048), (-49 / 128), (1053 / 2048), (527 / 1024), (1189 / 2048), (595 / 1024), (529 / 2048), (265 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-365 / 2048), (-785 / 2048), (-49 / 128), (1053 / 2048), (527 / 1024), (1189 / 2048), (595 / 1024), (529 / 2048), (265 / 1024)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRLLLLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRLLLLRRR : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-785 / 2048), (-49 / 128), (1053 / 2048), (527 / 1024), (1189 / 2048), (595 / 1024), (33 / 128), (265 / 1024)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-365 / 2048), (-785 / 2048), (-49 / 128), (1053 / 2048), (527 / 1024), (1189 / 2048), (595 / 1024), (33 / 128), (265 / 1024)⟩ : Box) 4 = (⟨(-183 / 1024), (-365 / 2048), (-785 / 2048), (-49 / 128), (1053 / 2048), (527 / 1024), (1189 / 2048), (595 / 1024), (33 / 128), (529 / 2048)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-365 / 2048), (-785 / 2048), (-49 / 128), (1053 / 2048), (527 / 1024), (1189 / 2048), (595 / 1024), (33 / 128), (265 / 1024)⟩ : Box) 4 = (⟨(-183 / 1024), (-365 / 2048), (-785 / 2048), (-49 / 128), (1053 / 2048), (527 / 1024), (1189 / 2048), (595 / 1024), (529 / 2048), (265 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-365 / 2048), (-785 / 2048), (-49 / 128), (1053 / 2048), (527 / 1024), (1189 / 2048), (595 / 1024), (33 / 128), (265 / 1024)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRLLLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRLLLLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRLLLLRR : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-785 / 2048), (-49 / 128), (1053 / 2048), (527 / 1024), (297 / 512), (595 / 1024), (33 / 128), (265 / 1024)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-365 / 2048), (-785 / 2048), (-49 / 128), (1053 / 2048), (527 / 1024), (297 / 512), (595 / 1024), (33 / 128), (265 / 1024)⟩ : Box) 3 = (⟨(-183 / 1024), (-365 / 2048), (-785 / 2048), (-49 / 128), (1053 / 2048), (527 / 1024), (297 / 512), (1189 / 2048), (33 / 128), (265 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-365 / 2048), (-785 / 2048), (-49 / 128), (1053 / 2048), (527 / 1024), (297 / 512), (595 / 1024), (33 / 128), (265 / 1024)⟩ : Box) 3 = (⟨(-183 / 1024), (-365 / 2048), (-785 / 2048), (-49 / 128), (1053 / 2048), (527 / 1024), (1189 / 2048), (595 / 1024), (33 / 128), (265 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-365 / 2048), (-785 / 2048), (-49 / 128), (1053 / 2048), (527 / 1024), (297 / 512), (595 / 1024), (33 / 128), (265 / 1024)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRLLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRLLLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRLLLLR : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-785 / 2048), (-49 / 128), (263 / 512), (527 / 1024), (297 / 512), (595 / 1024), (33 / 128), (265 / 1024)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-365 / 2048), (-785 / 2048), (-49 / 128), (263 / 512), (527 / 1024), (297 / 512), (595 / 1024), (33 / 128), (265 / 1024)⟩ : Box) 2 = (⟨(-183 / 1024), (-365 / 2048), (-785 / 2048), (-49 / 128), (263 / 512), (1053 / 2048), (297 / 512), (595 / 1024), (33 / 128), (265 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-365 / 2048), (-785 / 2048), (-49 / 128), (263 / 512), (527 / 1024), (297 / 512), (595 / 1024), (33 / 128), (265 / 1024)⟩ : Box) 2 = (⟨(-183 / 1024), (-365 / 2048), (-785 / 2048), (-49 / 128), (1053 / 2048), (527 / 1024), (297 / 512), (595 / 1024), (33 / 128), (265 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-365 / 2048), (-785 / 2048), (-49 / 128), (263 / 512), (527 / 1024), (297 / 512), (595 / 1024), (33 / 128), (265 / 1024)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRLLLL : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (297 / 512), (595 / 1024), (33 / 128), (265 / 1024)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (297 / 512), (595 / 1024), (33 / 128), (265 / 1024)⟩ : Box) 1 = (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-785 / 2048), (263 / 512), (527 / 1024), (297 / 512), (595 / 1024), (33 / 128), (265 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (297 / 512), (595 / 1024), (33 / 128), (265 / 1024)⟩ : Box) 1 = (⟨(-183 / 1024), (-365 / 2048), (-785 / 2048), (-49 / 128), (263 / 512), (527 / 1024), (297 / 512), (595 / 1024), (33 / 128), (265 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (297 / 512), (595 / 1024), (33 / 128), (265 / 1024)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRLLLRTree : Tree :=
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
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true)))))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (15679283 / 100000000) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (5 / 32) false)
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
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-60607241 / 100000000) true)))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRLLLR : Exterior false true false (⟨(-365 / 2048), (-91 / 512), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (297 / 512), (595 / 1024), (33 / 128), (265 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-365 / 2048), (-91 / 512), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (297 / 512), (595 / 1024), (33 / 128), (265 / 1024)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRLLL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (297 / 512), (595 / 1024), (33 / 128), (265 / 1024)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (297 / 512), (595 / 1024), (33 / 128), (265 / 1024)⟩ : Box) 0 = (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (297 / 512), (595 / 1024), (33 / 128), (265 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (297 / 512), (595 / 1024), (33 / 128), (265 / 1024)⟩ : Box) 0 = (⟨(-365 / 2048), (-91 / 512), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (297 / 512), (595 / 1024), (33 / 128), (265 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (297 / 512), (595 / 1024), (33 / 128), (265 / 1024)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (25000000 / 5300587) true)))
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
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.witness (25000000 / 5300587) true)))
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.witness (-1638027 / 6250000) true)))))
            (Tree.witness (-1638027 / 6250000) true)))))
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
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (25000000 / 5300587) true)))))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.witness (-39 / 64) true))))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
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
                          (Tree.witness (-60607241 / 100000000) true))
                        (Tree.witness (-60607241 / 100000000) true))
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
                    (Tree.witness (15679283 / 100000000) false)))))
            (Tree.witness (-1638027 / 6250000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRLLR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (297 / 512), (595 / 1024), (265 / 1024), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (297 / 512), (595 / 1024), (265 / 1024), (133 / 512)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRLL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (297 / 512), (595 / 1024), (33 / 128), (133 / 512)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (297 / 512), (595 / 1024), (33 / 128), (133 / 512)⟩ : Box) 4 = (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (297 / 512), (595 / 1024), (33 / 128), (265 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (297 / 512), (595 / 1024), (33 / 128), (133 / 512)⟩ : Box) 4 = (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (297 / 512), (595 / 1024), (265 / 1024), (133 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (297 / 512), (595 / 1024), (33 / 128), (133 / 512)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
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
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-192 / 149) false))
                  (Tree.split
                    (Tree.witness (5 / 32) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.split
                          (Tree.witness (-50000000 / 38852541) false)
                          (Tree.witness (5 / 32) false)))
                      (Tree.witness (15679283 / 100000000) false))))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false))))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (5 / 32) false))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRLR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (595 / 1024), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (595 / 1024), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) 3 = (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (297 / 512), (595 / 1024), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) 3 = (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (595 / 1024), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRRLLTree : Tree :=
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
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.split
                      (Tree.witness (-50000000 / 38852541) false)
                      (Tree.witness (-1638027 / 6250000) true)))
                  (Tree.witness (-50000000 / 38852541) false))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.split
                      (Tree.witness (-50000000 / 38852541) false)
                      (Tree.witness (-1638027 / 6250000) true)))
                  (Tree.witness (-50000000 / 38852541) false)))))
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-50000000 / 38852541) false)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.witness (-192 / 149) false))
                  (Tree.witness (-50000000 / 38852541) false))))))
        (Tree.witness (-50000000 / 38852541) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.witness (-192 / 149) false)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-192 / 149) false))
                  (Tree.witness (-50000000 / 38852541) false))
                (Tree.witness (-60607241 / 100000000) true)))))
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
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-1638027 / 6250000) true)))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-39 / 64) true))
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRRLL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (297 / 512), (595 / 1024), (33 / 128), (265 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (297 / 512), (595 / 1024), (33 / 128), (265 / 1024)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRRLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 149) false)
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRRLRLL : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-785 / 2048), (527 / 1024), (33 / 64), (297 / 512), (595 / 1024), (265 / 1024), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-785 / 2048), (527 / 1024), (33 / 64), (297 / 512), (595 / 1024), (265 / 1024), (133 / 512)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-192 / 149) false))))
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
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true))))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 149) false)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (192 / 41) true)))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-192 / 149) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-39 / 64) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-1638027 / 6250000) true))))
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
                  (Tree.witness (-1638027 / 6250000) true))))))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 149) false)
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRRLRLR : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-785 / 2048), (-49 / 128), (527 / 1024), (33 / 64), (297 / 512), (595 / 1024), (265 / 1024), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-365 / 2048), (-785 / 2048), (-49 / 128), (527 / 1024), (33 / 64), (297 / 512), (595 / 1024), (265 / 1024), (133 / 512)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRRLRL : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (297 / 512), (595 / 1024), (265 / 1024), (133 / 512)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (297 / 512), (595 / 1024), (265 / 1024), (133 / 512)⟩ : Box) 1 = (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-785 / 2048), (527 / 1024), (33 / 64), (297 / 512), (595 / 1024), (265 / 1024), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (297 / 512), (595 / 1024), (265 / 1024), (133 / 512)⟩ : Box) 1 = (⟨(-183 / 1024), (-365 / 2048), (-785 / 2048), (-49 / 128), (527 / 1024), (33 / 64), (297 / 512), (595 / 1024), (265 / 1024), (133 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (297 / 512), (595 / 1024), (265 / 1024), (133 / 512)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRRLRRTree : Tree :=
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
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-39 / 64) true))
            (Tree.witness (-60607241 / 100000000) true))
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
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (15679283 / 100000000) false))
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
                (Tree.witness (-39 / 64) true)))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-39 / 64) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRRLRR : Exterior false true false (⟨(-365 / 2048), (-91 / 512), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (297 / 512), (595 / 1024), (265 / 1024), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-365 / 2048), (-91 / 512), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (297 / 512), (595 / 1024), (265 / 1024), (133 / 512)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRRLR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (297 / 512), (595 / 1024), (265 / 1024), (133 / 512)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (297 / 512), (595 / 1024), (265 / 1024), (133 / 512)⟩ : Box) 0 = (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (297 / 512), (595 / 1024), (265 / 1024), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (297 / 512), (595 / 1024), (265 / 1024), (133 / 512)⟩ : Box) 0 = (⟨(-365 / 2048), (-91 / 512), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (297 / 512), (595 / 1024), (265 / 1024), (133 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (297 / 512), (595 / 1024), (265 / 1024), (133 / 512)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRRL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (297 / 512), (595 / 1024), (33 / 128), (133 / 512)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (297 / 512), (595 / 1024), (33 / 128), (133 / 512)⟩ : Box) 4 = (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (297 / 512), (595 / 1024), (33 / 128), (265 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (297 / 512), (595 / 1024), (33 / 128), (133 / 512)⟩ : Box) 4 = (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (297 / 512), (595 / 1024), (265 / 1024), (133 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (297 / 512), (595 / 1024), (33 / 128), (133 / 512)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-192 / 149) false)
    (Tree.split
      (Tree.witness (5 / 32) false)
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-50000000 / 38852541) false))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRRRL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (595 / 1024), (149 / 256), (33 / 128), (265 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (595 / 1024), (149 / 256), (33 / 128), (265 / 1024)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 149) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-50000000 / 38852541) false)))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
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
                            (Tree.witness (-1638027 / 6250000) true))
                          (Tree.witness (-50000000 / 38852541) false)))
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (-60607241 / 100000000) true)))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (5 / 32) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-192 / 149) false)))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 149) false)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (5 / 32) false)
                (Tree.witness (-192 / 149) false))))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRRRRL : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (595 / 1024), (149 / 256), (265 / 1024), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (595 / 1024), (149 / 256), (265 / 1024), (133 / 512)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 149) false)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-1638027 / 6250000) true))))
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
                  (Tree.witness (5 / 32) false)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (15679283 / 100000000) false))))))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-39 / 64) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-60607241 / 100000000) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.witness (15679283 / 100000000) false))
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
                    (Tree.witness (-1638027 / 6250000) true))))))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRRRRR : Exterior false true false (⟨(-365 / 2048), (-91 / 512), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (595 / 1024), (149 / 256), (265 / 1024), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-365 / 2048), (-91 / 512), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (595 / 1024), (149 / 256), (265 / 1024), (133 / 512)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRRRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (595 / 1024), (149 / 256), (265 / 1024), (133 / 512)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (595 / 1024), (149 / 256), (265 / 1024), (133 / 512)⟩ : Box) 0 = (⟨(-183 / 1024), (-365 / 2048), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (595 / 1024), (149 / 256), (265 / 1024), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (595 / 1024), (149 / 256), (265 / 1024), (133 / 512)⟩ : Box) 0 = (⟨(-365 / 2048), (-91 / 512), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (595 / 1024), (149 / 256), (265 / 1024), (133 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (595 / 1024), (149 / 256), (265 / 1024), (133 / 512)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (595 / 1024), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (595 / 1024), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) 4 = (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (595 / 1024), (149 / 256), (33 / 128), (265 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (595 / 1024), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) 4 = (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (595 / 1024), (149 / 256), (265 / 1024), (133 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (595 / 1024), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) 3 = (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (297 / 512), (595 / 1024), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) 3 = (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (595 / 1024), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) 2 = (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) 2 = (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) 1 = (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) 1 = (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLRR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLR_checked : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRRLR
private def cover7LRLRRLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-31 / 192) true)
                  (Tree.witness (-64 / 3) true))
                (Tree.witness (-11 / 64) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-181 / 192) true)
                  (Tree.witness (-48) true))
                (Tree.split
                  (Tree.witness (-59 / 64) true)
                  (Tree.witness (-96) true))))
            (Tree.split
              (Tree.witness (-31 / 192) true)
              (Tree.split
                (Tree.witness (-173 / 192) true)
                (Tree.witness (-5 / 32) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 47) false)
              (Tree.witness (-1) true))
            (Tree.witness (-89 / 96) true)))
        (Tree.split
          (Tree.witness (-32) true)
          (Tree.split
            (Tree.witness (192 / 91) false)
            (Tree.split
              (Tree.witness (-192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-47 / 48) true)
                  (Tree.witness (-192 / 7) true))
                (Tree.split
                  (Tree.witness (-185 / 192) true)
                  (Tree.witness (-48) true)))))))
      (Tree.split
        (Tree.split
          (Tree.witness (-1 / 6) true)
          (Tree.witness (-3 / 16) true))
        (Tree.split
          (Tree.witness (-96) true)
          (Tree.split
            (Tree.witness (32 / 15) false)
            (Tree.split
              (Tree.witness (-43 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-13 / 64) true)
                  (Tree.witness (-192) true))
                (Tree.witness (-7 / 32) true)))))))
    (Tree.split
      (Tree.split
        (Tree.witness (-15 / 16) true)
        (Tree.split
          (Tree.witness (192) true)
          (Tree.witness (-47 / 48) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-29 / 192) true)
              (Tree.split
                (Tree.witness (-31 / 32) true)
                (Tree.witness (-11 / 64) true)))
            (Tree.witness (-31 / 192) true))
          (Tree.witness (-1) true))
        (Tree.split
          (Tree.witness (48) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (96) true))
                (Tree.split
                  (Tree.witness (-37 / 192) true)
                  (Tree.witness (192 / 5) true)))
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (96 / 5) true))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (64) true))
                (Tree.witness (-37 / 192) true))
              (Tree.witness (-63 / 64) true)))))))

private theorem cover7LRLRRLLLLLL : Exterior false false false (⟨(-1), (-3 / 4), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(-1), (-3 / 4), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 cover7LRLRRLLLLLLTree (by decide +kernel)

private def cover7LRLRRLLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-11 / 64) true)
              (Tree.split
                (Tree.witness (-59 / 64) true)
                (Tree.witness (-11 / 64) true)))
            (Tree.split
              (Tree.witness (-35 / 192) true)
              (Tree.witness (-89 / 96) true)))
          (Tree.witness (-61 / 64) true))
        (Tree.split
          (Tree.witness (-96) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-19 / 96) true)
                  (Tree.witness (-64 / 3) true))
                (Tree.witness (-41 / 192) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-95 / 96) true)
                  (Tree.witness (-64) true))
                (Tree.split
                  (Tree.witness (-47 / 48) true)
                  (Tree.witness (-192) true))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-15 / 16) true)
                  (Tree.witness (-48) true))
                (Tree.witness (-11 / 48) true))
              (Tree.split
                (Tree.witness (-23 / 24) true)
                (Tree.split
                  (Tree.witness (-191 / 192) true)
                  (Tree.witness (96) true)))))))
      (Tree.split
        (Tree.witness (-3 / 16) true)
        (Tree.split
          (Tree.witness (96) true)
          (Tree.witness (-5 / 24) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (-23 / 24) true)
        (Tree.split
          (Tree.witness (192 / 5) true)
          (Tree.witness (-191 / 192) true)))
      (Tree.split
        (Tree.witness (-11 / 64) true)
        (Tree.split
          (Tree.witness (192 / 7) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-23 / 24) true)
                (Tree.witness (-41 / 192) true))
              (Tree.witness (-1) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-191 / 192) true)
                (Tree.witness (-43 / 192) true))
              (Tree.witness (-1) true)))))))

private theorem cover7LRLRRLLLLLR : Exterior false false false (⟨(-3 / 4), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(-3 / 4), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 cover7LRLRRLLLLLRTree (by decide +kernel)


private theorem cover7LRLRRLLLLL : Exterior false false false (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(-1), (-3 / 4), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(-3 / 4), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover7LRLRRLLLLLL) (hr.symm ▸ cover7LRLRRLLLLLR)

private def cover7LRLRRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 49) false)
              (Tree.split
                (Tree.witness (96 / 49) false)
                (Tree.witness (-1) true)))
            (Tree.split
              (Tree.witness (24 / 13) false)
              (Tree.split
                (Tree.witness (96 / 53) false)
                (Tree.witness (-1) true)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 49) false)
              (Tree.split
                (Tree.witness (-43 / 192) true)
                (Tree.witness (-1) true)))
            (Tree.witness (-1) true))
          (Tree.witness (192 / 103) false)))
      (Tree.witness (-1) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (-24) true))
                  (Tree.witness (-23 / 96) true))
                (Tree.witness (-1) true))
              (Tree.split
                (Tree.witness (-15 / 64) true)
                (Tree.witness (-1) true)))
            (Tree.witness (-1) true)))
        (Tree.split
          (Tree.witness (-63 / 64) true)
          (Tree.split
            (Tree.witness (-15 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-1) true))
              (Tree.witness (-49 / 192) true)))))
      (Tree.witness (-1) true)))

private theorem cover7LRLRRLLLLR : Exterior false false false (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 0 cover7LRLRRLLLLRTree (by decide +kernel)


private theorem cover7LRLRRLLLL : Exterior false false false (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover7LRLRRLLLLL) (hr.symm ▸ cover7LRLRRLLLLR)

private def cover7LRLRRLLLRLTree : Tree :=
  (Tree.witness (192 / 7) true)

private theorem cover7LRLRRLLLRL : Exterior false false false (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 0 cover7LRLRRLLLRLTree (by decide +kernel)

private def cover7LRLRRLLLRRLTree : Tree :=
  (Tree.split
    (Tree.witness (96 / 49) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192) true)
              (Tree.witness (-1) true))
            (Tree.split
              (Tree.witness (48) true)
              (Tree.witness (-1) true)))
          (Tree.witness (-1) true))
        (Tree.split
          (Tree.witness (192) true)
          (Tree.split
            (Tree.witness (96 / 47) false)
            (Tree.split
              (Tree.witness (-64) true)
              (Tree.witness (-1) true)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (2) false)
            (Tree.split
              (Tree.witness (64 / 3) true)
              (Tree.witness (-192 / 191) true)))
          (Tree.witness (-48 / 47) true))
        (Tree.witness (192 / 11) true))))

private theorem cover7LRLRRLLLRRL : Exterior false false false (⟨(-1), (-3 / 4), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1), (-3 / 4), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 1 cover7LRLRRLLLRRLTree (by decide +kernel)

private def cover7LRLRRLLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-96) true)
            (Tree.split
              (Tree.witness (-96) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (-64) true))
                (Tree.split
                  (Tree.witness (-191 / 192) true)
                  (Tree.witness (-192) true)))))
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 3) true)
              (Tree.split
                (Tree.witness (-32) true)
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (-192 / 5) true))))
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 7) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (96) true))))))
        (Tree.witness (-192) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 7) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (192 / 11) true)))
          (Tree.split
            (Tree.witness (48 / 25) false)
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.witness (192 / 5) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-1) true)
        (Tree.split
          (Tree.witness (32) true)
          (Tree.split
            (Tree.split
              (Tree.witness (192) true)
              (Tree.witness (-1) true))
            (Tree.split
              (Tree.split
                (Tree.witness (29 / 48) false)
                (Tree.witness (192 / 5) true))
              (Tree.witness (-1) true)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 11) true)
              (Tree.witness (-1) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (-11 / 48) true))
              (Tree.witness (-1) true)))
          (Tree.witness (-1) true))
        (Tree.split
          (Tree.witness (192 / 7) true)
          (Tree.split
            (Tree.witness (192 / 11) true)
            (Tree.split
              (Tree.witness (64 / 3) true)
              (Tree.witness (-64 / 63) true)))))))

private theorem cover7LRLRRLLLRRR : Exterior false false false (⟨(-3 / 4), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) :=
  check_sound false false false (⟨(-3 / 4), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 1 cover7LRLRRLLLRRRTree (by decide +kernel)


private theorem cover7LRLRRLLLRR : Exterior false false false (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 0 = (⟨(-1), (-3 / 4), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 0 = (⟨(-3 / 4), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 0 (hl.symm ▸ cover7LRLRRLLLRRL) (hr.symm ▸ cover7LRLRRLLLRRR)


private theorem cover7LRLRRLLLR : Exterior false false false (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover7LRLRRLLLRL) (hr.symm ▸ cover7LRLRRLLLRR)


private theorem cover7LRLRRLLL : Exterior false false false (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover7LRLRRLLLL) (hr.symm ▸ cover7LRLRRLLLR)

private def cover7LRLRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-35 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-35 / 192) true)
              (Tree.split
                (Tree.witness (96 / 5) true)
                (Tree.witness (-37 / 192) true)))
            (Tree.witness (-19 / 96) true)))
        (Tree.witness (-35 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.witness (12 / 7) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 53) false)
                  (Tree.witness (-15 / 64) true))
                (Tree.witness (-48 / 47) true)))
            (Tree.witness (-11 / 48) true)))
        (Tree.split
          (Tree.witness (-47 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.witness (-23 / 96) true))
            (Tree.witness (-1 / 4) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 5) true)
            (Tree.split
              (Tree.split
                (Tree.witness (32) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (64 / 3) true)))
          (Tree.witness (192 / 19) true))
        (Tree.split
          (Tree.split
            (Tree.witness (24) true)
            (Tree.split
              (Tree.witness (-15 / 64) true)
              (Tree.witness (96 / 5) true)))
          (Tree.witness (32 / 3) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (32 / 17) false)
          (Tree.split
            (Tree.witness (24 / 13) false)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (192 / 103) false))))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 7) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-1) true)
                      (Tree.witness (-1638027 / 6250000) true)))
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (32 / 3) true))
            (Tree.witness (-1638027 / 6250000) true))))))

private theorem cover7LRLRRLLR : Exterior false false false (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 cover7LRLRRLLRTree (by decide +kernel)


private theorem cover7LRLRRLL : Exterior false false false (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover7LRLRRLLL) (hr.symm ▸ cover7LRLRRLLR)

private def cover7LRLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.split
                (Tree.witness (139 / 192) false)
                (Tree.witness (-1) true)))
            (Tree.split
              (Tree.witness (-31 / 32) true)
              (Tree.split
                (Tree.witness (145 / 192) false)
                (Tree.witness (-1) true))))
          (Tree.split
            (Tree.witness (-187 / 192) true)
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.witness (139 / 192) false))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.witness (17 / 24) false))
            (Tree.split
              (Tree.witness (-95 / 96) true)
              (Tree.split
                (Tree.witness (47 / 64) false)
                (Tree.witness (-1) true))))
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.witness (45 / 64) false)))))
      (Tree.witness (-1) true))
    (Tree.split
      (Tree.witness (35 / 48) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.split
                (Tree.witness (96 / 7) true)
                (Tree.witness (-1) true))))
          (Tree.witness (-1) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.split
                (Tree.witness (125 / 192) false)
                (Tree.witness (-1) true))))
          (Tree.witness (-1) true)))))

private theorem cover7LRLRRLRL : Exterior false false false (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 3 cover7LRLRRLRLTree (by decide +kernel)

private def cover7LRLRRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-35 / 192) true)
            (Tree.split
              (Tree.witness (37 / 48) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1) true)
                      (Tree.witness (192 / 17) true))
                    (Tree.witness (-41 / 192) true))
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (-41 / 192) true)))
                (Tree.witness (-13 / 64) true))))
          (Tree.witness (-37 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-35 / 192) true)
            (Tree.witness (73 / 96) false))
          (Tree.witness (-19 / 96) true)))
      (Tree.witness (-11 / 64) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.witness (-7 / 32) true))
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.witness (-7 / 32) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.witness (-23 / 96) true))
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.witness (-23 / 96) true)))))

private theorem cover7LRLRRLRRL : Exterior false false false (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) 4 cover7LRLRRLRRLTree (by decide +kernel)

private def cover7LRLRRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (8) true)
        (Tree.witness (137 / 192) false))
      (Tree.split
        (Tree.witness (96 / 11) true)
        (Tree.witness (45 / 64) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 35) false)
                  (Tree.witness (-64 / 61) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 191) true)
                    (Tree.witness (-11 / 48) true))
                  (Tree.witness (-64 / 61) true)))
              (Tree.witness (-96 / 95) true))
            (Tree.split
              (Tree.witness (12) true)
              (Tree.witness (192 / 107) false)))
          (Tree.split
            (Tree.witness (-23 / 96) true)
            (Tree.split
              (Tree.witness (8) true)
              (Tree.witness (64 / 39) false))))
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 63) true)
            (Tree.split
              (Tree.witness (131 / 192) false)
              (Tree.witness (-192 / 185) true)))
          (Tree.split
            (Tree.witness (-23 / 96) true)
            (Tree.split
              (Tree.witness (17 / 24) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 39) false)
                  (Tree.split
                    (Tree.witness (-96 / 89) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-48 / 43) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (133 / 192) false)
                    (Tree.witness (-1638027 / 6250000) true))))))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (-1 / 4) true))
                  (Tree.witness (-32 / 31) true))
                (Tree.split
                  (Tree.witness (-15 / 64) true)
                  (Tree.witness (-1) true)))
              (Tree.witness (-1) true))
            (Tree.split
              (Tree.witness (12) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (48 / 5) true)
                  (Tree.witness (-64 / 61) true))
                (Tree.split
                  (Tree.witness (64 / 7) true)
                  (Tree.witness (-32 / 31) true)))))
          (Tree.witness (-1 / 4) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.split
              (Tree.witness (31 / 48) false)
              (Tree.witness (-192 / 187) true)))
          (Tree.witness (-47 / 192) true)))))

private theorem cover7LRLRRLRRR : Exterior false false false (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) 4 cover7LRLRRLRRRTree (by decide +kernel)


private theorem cover7LRLRRLRR : Exterior false false false (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover7LRLRRLRRL) (hr.symm ▸ cover7LRLRRLRRR)


private theorem cover7LRLRRLR : Exterior false false false (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover7LRLRRLRL) (hr.symm ▸ cover7LRLRRLRR)


private theorem cover7LRLRRL : Exterior false false false (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover7LRLRRLL) (hr.symm ▸ cover7LRLRRLR)

private def cover7LRLRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-85 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.witness (96) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-29 / 32) true)
                      (Tree.witness (-192) true))
                    (Tree.witness (32) true))
                  (Tree.split
                    (Tree.witness (-11 / 12) true)
                    (Tree.witness (24) true))))
              (Tree.split
                (Tree.split
                  (Tree.witness (-41 / 192) true)
                  (Tree.witness (-47 / 48) true))
                (Tree.witness (-91 / 96) true))))
          (Tree.split
            (Tree.witness (-37 / 192) true)
            (Tree.split
              (Tree.witness (64 / 3) true)
              (Tree.witness (-11 / 48) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (-95 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.witness (16) true)
                (Tree.witness (-23 / 24) true))
              (Tree.witness (-1) true)))
          (Tree.split
            (Tree.witness (-61 / 64) true)
            (Tree.split
              (Tree.witness (12) true)
              (Tree.witness (-191 / 192) true)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-187 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-175 / 192) true)
                    (Tree.split
                      (Tree.witness (-181 / 192) true)
                      (Tree.witness (32) true)))
                  (Tree.witness (-61 / 64) true))
                (Tree.witness (-61 / 64) true))
              (Tree.witness (-1) true)))
          (Tree.split
            (Tree.witness (-89 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-175 / 192) true)
                      (Tree.witness (192 / 7) true))
                    (Tree.witness (-7 / 32) true))
                  (Tree.split
                    (Tree.witness (-89 / 96) true)
                    (Tree.split
                      (Tree.witness (-181 / 192) true)
                      (Tree.witness (24) true))))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-89 / 96) true)
                    (Tree.witness (19 / 192) false))
                  (Tree.witness (-23 / 24) true)))
              (Tree.split
                (Tree.witness (-7 / 32) true)
                (Tree.witness (-1) true)))))
        (Tree.witness (-61 / 64) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.witness (-1 / 4) true)))
        (Tree.witness (-1) true))
      (Tree.witness (-1) true)))

private theorem cover7LRLRRRLLL : Exterior false false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 4 cover7LRLRRRLLLTree (by decide +kernel)

private def cover7LRLRRRLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192) true)
          (Tree.split
            (Tree.witness (96) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192) true)
                    (Tree.witness (-23 / 24) true))
                  (Tree.witness (192) true))
                (Tree.witness (24) true))
              (Tree.split
                (Tree.witness (-11 / 12) true)
                (Tree.witness (24) true)))))
        (Tree.witness (96) true))
      (Tree.witness (96 / 5) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (23 / 32) false)
          (Tree.split
            (Tree.witness (133 / 192) false)
            (Tree.witness (-95 / 96) true)))
        (Tree.witness (131 / 192) false))
      (Tree.witness (64 / 5) true)))

private theorem cover7LRLRRRLLRLL : Exterior false false false (⟨(-1 / 2), (-1 / 4), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (-1 / 4), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 1 cover7LRLRRRLLRLLTree (by decide +kernel)

private def cover7LRLRRRLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (64) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-55 / 64) true)
                (Tree.split
                  (Tree.witness (-43 / 48) true)
                  (Tree.witness (48) true)))
              (Tree.witness (-59 / 64) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-31 / 32) true)
                  (Tree.split
                    (Tree.witness (64) true)
                    (Tree.witness (-31 / 32) true)))
                (Tree.split
                  (Tree.witness (-61 / 64) true)
                  (Tree.split
                    (Tree.witness (64) true)
                    (Tree.witness (-179 / 192) true))))
              (Tree.witness (-47 / 48) true))
            (Tree.witness (-187 / 192) true)))
        (Tree.split
          (Tree.witness (48) true)
          (Tree.split
            (Tree.witness (192 / 7) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-181 / 192) true)
                  (Tree.witness (192 / 85) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 7) true)
                    (Tree.witness (-63 / 64) true))
                  (Tree.witness (192 / 85) false)))
              (Tree.witness (-185 / 192) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (96 / 5) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-23 / 96) true)
              (Tree.split
                (Tree.witness (-181 / 192) true)
                (Tree.split
                  (Tree.witness (-187 / 192) true)
                  (Tree.witness (96 / 5) true))))
            (Tree.split
              (Tree.split
                (Tree.witness (-181 / 192) true)
                (Tree.witness (-49 / 192) true))
              (Tree.witness (-1) true))))
        (Tree.split
          (Tree.witness (192 / 5) true)
          (Tree.split
            (Tree.witness (24) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 7) true)
                    (Tree.split
                      (Tree.witness (-49 / 192) true)
                      (Tree.witness (-1) true)))
                  (Tree.witness (192 / 11) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (24) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (192 / 11) true)))
              (Tree.witness (96 / 7) true))))))
    (Tree.split
      (Tree.split
        (Tree.witness (-173 / 192) true)
        (Tree.split
          (Tree.witness (24) true)
          (Tree.witness (-23 / 24) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (96 / 7) true)
          (Tree.witness (-1) true))
        (Tree.witness (192 / 19) true))))

private theorem cover7LRLRRRLLRLR : Exterior false false false (⟨(-1 / 4), (0), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 4), (0), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 1 cover7LRLRRRLLRLRTree (by decide +kernel)


private theorem cover7LRLRRRLLRL : Exterior false false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 2), (-1 / 4), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 4), (0), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover7LRLRRRLLRLL) (hr.symm ▸ cover7LRLRRRLLRLR)

private def cover7LRLRRRLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1 / 4) true)
                  (Tree.witness (192) true))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-47 / 48) true)
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (192 / 5) true))))
            (Tree.split
              (Tree.witness (-49 / 192) true)
              (Tree.witness (-1) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-1) true))
            (Tree.witness (-96 / 49) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (96) true)
            (Tree.split
              (Tree.split
                (Tree.witness (121 / 192) false)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (48) true)))
              (Tree.split
                (Tree.witness (39 / 64) false)
                (Tree.witness (64 / 3) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (192) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (39 / 64) false)
                    (Tree.witness (-1) true))
                  (Tree.witness (7 / 12) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (48) true)
                    (Tree.witness (-96 / 47) false))
                  (Tree.witness (64) true))))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (19 / 32) false)
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (29 / 48) false)))))))
      (Tree.split
        (Tree.witness (-49 / 192) true)
        (Tree.split
          (Tree.witness (192 / 11) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (192 / 11) true))
            (Tree.witness (-1638027 / 6250000) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-1) true)
        (Tree.split
          (Tree.witness (119 / 192) false)
          (Tree.witness (-1) true)))
      (Tree.split
        (Tree.witness (-1) true)
        (Tree.split
          (Tree.witness (12) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (24) true))
                (Tree.witness (12) true))
              (Tree.witness (-1) true))
            (Tree.witness (-1) true))))))

private theorem cover7LRLRRRLLRRL : Exterior false false false (⟨(-1 / 2), (-1 / 4), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (-1 / 4), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 1 cover7LRLRRRLLRRLTree (by decide +kernel)

private def cover7LRLRRRLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-1) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (41 / 64) false)
                      (Tree.witness (-1) true))
                    (Tree.witness (-1) true))
                  (Tree.witness (39 / 64) false))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (64 / 3) true)
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.witness (-95 / 96) true))
            (Tree.witness (-47 / 48) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-29 / 96) true)
              (Tree.witness (-1) true))
            (Tree.witness (-1) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-25 / 96) true)
            (Tree.witness (-1) true))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (96 / 7) true))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (192 / 91) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-1) true)))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-1) true))))))
    (Tree.witness (-1) true))

private theorem cover7LRLRRRLLRRR : Exterior false false false (⟨(-1 / 4), (0), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 4), (0), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 1 cover7LRLRRRLLRRRTree (by decide +kernel)


private theorem cover7LRLRRRLLRR : Exterior false false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 0 = (⟨(-1 / 2), (-1 / 4), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 0 = (⟨(-1 / 4), (0), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 0 (hl.symm ▸ cover7LRLRRRLLRRL) (hr.symm ▸ cover7LRLRRRLLRRR)


private theorem cover7LRLRRRLLR : Exterior false false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) 4 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) 4 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover7LRLRRRLLRL) (hr.symm ▸ cover7LRLRRRLLRR)


private theorem cover7LRLRRRLL : Exterior false false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover7LRLRRRLLL) (hr.symm ▸ cover7LRLRRRLLR)

private def cover7LRLRRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-37 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-19 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-7 / 32) true)
                (Tree.witness (5 / 48) false))
              (Tree.witness (-1 / 4) true)))
          (Tree.witness (-43 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-181 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-23 / 24) true)
                      (Tree.witness (16) true))
                    (Tree.witness (-43 / 192) true))
                  (Tree.split
                    (Tree.witness (-61 / 64) true)
                    (Tree.witness (-5 / 24) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-47 / 48) true)
                    (Tree.witness (5 / 48) false))
                  (Tree.witness (-31 / 32) true)))
              (Tree.witness (-191 / 192) true)))
          (Tree.witness (-13 / 64) true))))
    (Tree.split
      (Tree.witness (-11 / 48) true)
      (Tree.split
        (Tree.witness (-47 / 192) true)
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.witness (-49 / 192) true)))))

private theorem cover7LRLRRRLRL : Exterior false false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) 4 cover7LRLRRRLRLTree (by decide +kernel)

private def cover7LRLRRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (32 / 3) true)
          (Tree.witness (-11 / 48) true))
        (Tree.witness (96 / 11) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 3) true)
              (Tree.witness (-1 / 4) true))
            (Tree.split
              (Tree.witness (24) true)
              (Tree.split
                (Tree.witness (16) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (12) true)))))
          (Tree.split
            (Tree.witness (-15 / 64) true)
            (Tree.split
              (Tree.witness (12) true)
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (12) true)
              (Tree.split
                (Tree.witness (64 / 7) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (-49 / 192) true))
                  (Tree.witness (-1) true))))
            (Tree.witness (32 / 3) true))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 23) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (96 / 11) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (192 / 17) true)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 7) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-1) true)))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-1) true))))
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover7LRLRRRLRR : Exterior false false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) 4 cover7LRLRRRLRRTree (by decide +kernel)


private theorem cover7LRLRRRLR : Exterior false false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover7LRLRRRLRL) (hr.symm ▸ cover7LRLRRRLRR)


private theorem cover7LRLRRRL : Exterior false false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover7LRLRRRLL) (hr.symm ▸ cover7LRLRRRLR)

private def cover7LRLRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.split
                (Tree.witness (3 / 4) false)
                (Tree.witness (-1) true))))
          (Tree.witness (-1) true))
        (Tree.witness (-1) true))
      (Tree.witness (-1) true))
    (Tree.split
      (Tree.split
        (Tree.witness (45 / 64) false)
        (Tree.split
          (Tree.split
            (Tree.witness (67 / 96) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (137 / 192) false)
                  (Tree.witness (-1) true))
                (Tree.witness (-1) true))
              (Tree.split
                (Tree.witness (137 / 192) false)
                (Tree.witness (-1) true))))
          (Tree.witness (133 / 192) false)))
      (Tree.witness (-1) true)))

private theorem cover7LRLRRRRL : Exterior false false false (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 3 cover7LRLRRRRLTree (by decide +kernel)

private def cover7LRLRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-17 / 96) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1) true)
                      (Tree.witness (-19 / 96) true))
                    (Tree.witness (37 / 48) false))
                  (Tree.witness (-1) true))
                (Tree.witness (-1) true)))
            (Tree.split
              (Tree.witness (-19 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-7 / 32) true)
                  (Tree.split
                    (Tree.witness (-37 / 192) true)
                    (Tree.witness (-3 / 16) true)))
                (Tree.witness (-47 / 192) true))))
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.witness (-37 / 192) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (-41 / 192) true)
          (Tree.witness (-1) true))
        (Tree.witness (-1) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 25) true)
          (Tree.witness (67 / 96) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 7) true)
                (Tree.witness (-1) true))
              (Tree.witness (64 / 7) true))
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 29) true)
                (Tree.witness (-23 / 96) true))
              (Tree.witness (192 / 25) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (23 / 32) false)
                (Tree.witness (-1) true))
              (Tree.witness (133 / 192) false))
            (Tree.split
              (Tree.split
                (Tree.witness (139 / 192) false)
                (Tree.witness (-15 / 64) true))
              (Tree.witness (45 / 64) false)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.split
                (Tree.witness (64 / 7) true)
                (Tree.witness (-24 / 23) true)))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.witness (61 / 96) false))
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.witness (-1638027 / 6250000) true))))))

private theorem cover7LRLRRRRR : Exterior false false false (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 cover7LRLRRRRRTree (by decide +kernel)


private theorem cover7LRLRRRR : Exterior false false false (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover7LRLRRRRL) (hr.symm ▸ cover7LRLRRRRR)


private theorem cover7LRLRRR : Exterior false false false (⟨(-1 / 2), (0), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 2), (0), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover7LRLRRRL) (hr.symm ▸ cover7LRLRRRR)


private theorem cover7LRLRR : Exterior false false false (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(-1 / 2), (0), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover7LRLRRL) (hr.symm ▸ cover7LRLRRR)

public theorem cover7LRLRR_checked : Exterior false false false (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := cover7LRLRR

end CFM.Six.PhaseCover
