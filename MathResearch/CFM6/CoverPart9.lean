module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover0RLRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (35 / 64) false)
        (Tree.witness (-13 / 32) true))
      (Tree.witness (47 / 96) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-71 / 192) true)
          (Tree.split
            (Tree.witness (15 / 32) false)
            (Tree.split
              (Tree.witness (49 / 96) false)
              (Tree.witness (-17 / 48) true))))
        (Tree.witness (-25 / 64) true))
      (Tree.witness (43 / 96) false)))

private theorem cover0RLRLLLL : Exterior true true true (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true true true (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 cover0RLRLLLLTree (by decide +kernel)

private def cover0RLRLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (55 / 96) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-77 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-3 / 8) true)
                  (Tree.split
                    (Tree.witness (-17 / 48) true)
                    (Tree.split
                      (Tree.witness (-5 / 192) false)
                      (Tree.split
                        (Tree.witness (-1 / 96) false)
                        (Tree.witness (103 / 192) false)))))
                (Tree.witness (-19 / 48) true))
              (Tree.witness (101 / 192) false)))
          (Tree.split
            (Tree.witness (-1 / 24) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (9 / 16) false)
                  (Tree.witness (-5 / 192) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-13 / 32) true)
                    (Tree.split
                      (Tree.witness (-19 / 48) true)
                      (Tree.split
                        (Tree.witness (-192 / 191) true)
                        (Tree.witness (101 / 192) false))))
                  (Tree.witness (-1 / 32) false)))
              (Tree.split
                (Tree.witness (53 / 96) false)
                (Tree.split
                  (Tree.witness (-77 / 192) true)
                  (Tree.witness (-1 / 24) false)))))))
      (Tree.witness (-19 / 48) true))
    (Tree.split
      (Tree.witness (35 / 64) false)
      (Tree.witness (-95 / 192) true)))

private theorem cover0RLRLLLRL : Exterior true true true (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true true true (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 cover0RLRLLLRLTree (by decide +kernel)

private def cover0RLRLLLRRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-73 / 192) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (53 / 96) false)
          (Tree.witness (-3 / 8) true))
        (Tree.witness (49 / 96) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-67 / 192) true)
            (Tree.split
              (Tree.witness (-35 / 96) true)
              (Tree.witness (-1) true)))
          (Tree.witness (-3 / 8) true))
        (Tree.witness (17 / 32) false))))

private theorem cover0RLRLLLRRLLL : Exterior true true true (⟨(0), (1 / 4), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true true true (⟨(0), (1 / 4), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 1 cover0RLRLLLRRLLLTree (by decide +kernel)

private def cover0RLRLLLRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-23 / 64) true)
          (Tree.split
            (Tree.witness (-11 / 32) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (107 / 192) false))
              (Tree.witness (-1) true))))
        (Tree.witness (-3 / 8) true))
      (Tree.witness (17 / 32) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-35 / 96) true)
          (Tree.split
            (Tree.witness (-67 / 192) true)
            (Tree.witness (-1) true)))
        (Tree.witness (-3 / 8) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-3 / 8) true)
          (Tree.split
            (Tree.witness (101 / 192) false)
            (Tree.witness (96 / 43) false)))
        (Tree.witness (-25 / 64) true))))

private theorem cover0RLRLLLRRLLRL : Exterior true true true (⟨(1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true true true (⟨(1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 2 cover0RLRLLLRRLLRLTree (by decide +kernel)

private def cover0RLRLLLRRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (103 / 192) false))
              (Tree.witness (-1) true))
            (Tree.witness (-1) true))
          (Tree.witness (-1) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-73 / 192) true)
            (Tree.witness (-192 / 191) true))
          (Tree.witness (-192 / 185) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (103 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (35 / 64) false)
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (101 / 192) false)))
            (Tree.witness (-1) true)))
        (Tree.split
          (Tree.witness (33 / 64) false)
          (Tree.split
            (Tree.split
              (Tree.witness (101 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 191) true)
                  (Tree.witness (-13 / 32) true))
                (Tree.witness (1 / 2) false)))
            (Tree.split
              (Tree.witness (-1 / 24) false)
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (101 / 192) false)))))))
    (Tree.split
      (Tree.witness (-32 / 31) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (103 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (16 / 7) false)
                  (Tree.witness (-3 / 8) true))
                (Tree.witness (33 / 64) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (25 / 48) false))
              (Tree.witness (-1) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (16 / 7) false))
              (Tree.witness (-64 / 63) true))
            (Tree.witness (-1) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-77 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 191) true)
                (Tree.witness (95 / 192) false))
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (49 / 96) false))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 47) true)
                (Tree.witness (33 / 64) false))
              (Tree.split
                (Tree.witness (-192 / 191) true)
                (Tree.split
                  (Tree.witness (32 / 15) false)
                  (Tree.witness (-79 / 192) true))))
            (Tree.witness (-1) true))))))

private theorem cover0RLRLLLRRLLRR : Exterior true true true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true true true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 2 cover0RLRLLLRRLLRRTree (by decide +kernel)


private theorem cover0RLRLLLRRLLR : Exterior true true true (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 1 (hl.symm ▸ cover0RLRLLLRRLLRL) (hr.symm ▸ cover0RLRLLLRRLLRR)


private theorem cover0RLRLLLRRLL : Exterior true true true (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(0), (1 / 4), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 0 (hl.symm ▸ cover0RLRLLLRRLLL) (hr.symm ▸ cover0RLRLLLRRLLR)

private def cover0RLRLLLRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-5 / 12) true)
    (Tree.split
      (Tree.witness (-79 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-13 / 32) true)
              (Tree.split
                (Tree.witness (-13 / 32) true)
                (Tree.witness (-16 / 15) true)))
            (Tree.witness (-85 / 192) true))
          (Tree.witness (-13 / 32) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-19 / 48) true)
              (Tree.witness (-96 / 91) true))
            (Tree.witness (-41 / 96) true))
          (Tree.witness (-37 / 96) true)))))

private theorem cover0RLRLLLRRLR : Exterior true true true (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true true true (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 0 cover0RLRLLLRRLRTree (by decide +kernel)


private theorem cover0RLRLLLRRL : Exterior true true true (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover0RLRLLLRRLL) (hr.symm ▸ cover0RLRLLLRRLR)

private def cover0RLRLLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (31 / 64) false)
      (Tree.split
        (Tree.witness (47 / 96) false)
        (Tree.split
          (Tree.witness (33 / 64) false)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 89) false)
              (Tree.witness (101 / 192) false))
            (Tree.witness (23 / 48) false)))))
    (Tree.split
      (Tree.witness (-15 / 32) true)
      (Tree.split
        (Tree.witness (-29 / 64) true)
        (Tree.split
          (Tree.witness (-29 / 64) true)
          (Tree.split
            (Tree.witness (-83 / 192) true)
            (Tree.witness (41 / 96) false))))))

private theorem cover0RLRLLLRRR : Exterior true true true (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (0)⟩ : Box) :=
  check_sound true true true (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 cover0RLRLLLRRRTree (by decide +kernel)


private theorem cover0RLRLLLRR : Exterior true true true (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover0RLRLLLRRL) (hr.symm ▸ cover0RLRLLLRRR)


private theorem cover0RLRLLLR : Exterior true true true (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover0RLRLLLRL) (hr.symm ▸ cover0RLRLLLRR)


private theorem cover0RLRLLL : Exterior true true true (⟨(0), (1 / 2), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(0), (1 / 2), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover0RLRLLLL) (hr.symm ▸ cover0RLRLLLR)

public theorem cover0RLRLLL_checked : Exterior true true true (⟨(0), (1 / 2), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := cover0RLRLLL
private def cover5LLRRRRRLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (64 / 9) true)
        (Tree.split
          (Tree.split
            (Tree.witness (48 / 7) true)
            (Tree.split
              (Tree.witness (192 / 29) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (48 / 7) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (192 / 31) true))))
          (Tree.witness (64 / 9) true)))
      (Tree.witness (96 / 17) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 5) true)
            (Tree.split
              (Tree.witness (32 / 5) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (11 / 64) false)
                    (Tree.witness (32 / 5) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (96 / 17) true))))
          (Tree.witness (192 / 29) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (32 / 5) true))
              (Tree.witness (31 / 192) false))
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (6) true)
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.split
            (Tree.witness (32 / 5) true)
            (Tree.split
              (Tree.witness (32 / 5) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (25000000 / 5300587) true))))))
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
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.witness (25000000 / 5300587) true)))))

private theorem cover5LLRRRRRLLLRLL : Exterior false true false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 cover5LLRRRRRLLLRLLTree (by decide +kernel)

public theorem cover5LLRRRRRLLLRLL_checked : Exterior false true false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := cover5LLRRRRRLLLRLL
private def cover5LLRRRRRLLLRLRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (32 / 5) true)
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 11) true)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (64 / 11) true)
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (192 / 31) true)))
        (Tree.witness (25000000 / 5300587) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-113 / 192) true)
        (Tree.witness (96 / 17) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (6) true))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (16 / 3) true)))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (96 / 17) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 37) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (192 / 35) true)
                        (Tree.witness (-60607241 / 100000000) true))
                      (Tree.witness (25000000 / 5300587) true)))
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 37) true)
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
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.witness (-60607241 / 100000000) true))
                      (Tree.witness (25000000 / 5300587) true))))))
            (Tree.witness (25000000 / 5300587) true))))))

private theorem cover5LLRRRRRLLLRLRRLLR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 2 cover5LLRRRRRLLLRLRRLLRTree (by decide +kernel)

public theorem cover5LLRRRRRLLLRLRRLLR_checked : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := cover5LLRRRRRLLLRLRRLLR
private def cover5LLRRRRRLRLRLRLLLLRLRLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 155) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 19) true)
              (Tree.split
                (Tree.witness (96 / 19) true)
                (Tree.witness (-50000000 / 38852541) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-96 / 77) false)
                      (Tree.split
                        (Tree.witness (-48 / 19) true)
                        (Tree.split
                          (Tree.witness (192 / 37) true)
                          (Tree.witness (-192 / 155) false))))
                    (Tree.split
                      (Tree.witness (-64 / 25) true)
                      (Tree.split
                        (Tree.witness (-48 / 19) true)
                        (Tree.witness (192 / 37) true))))
                  (Tree.witness (-96 / 37) true))
                (Tree.witness (-96 / 77) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 37) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-96 / 77) false)
                      (Tree.witness (31 / 192) false))
                    (Tree.witness (192 / 37) true)))
                (Tree.witness (-64 / 51) false)))))
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (-64 / 51) false)
            (Tree.split
              (Tree.witness (-96 / 37) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (1 / 6) false)
                          (Tree.witness (-96 / 77) false))
                        (Tree.witness (192 / 37) true))
                      (Tree.witness (31 / 192) false)))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-50000000 / 38852541) false))))))
      (Tree.witness (-50000000 / 38852541) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-16 / 13) false)
            (Tree.split
              (Tree.witness (-96 / 77) false)
              (Tree.split
                (Tree.witness (16 / 3) true)
                (Tree.witness (-50000000 / 38852541) false))))
          (Tree.split
            (Tree.witness (192 / 37) true)
            (Tree.split
              (Tree.split
                (Tree.witness (16 / 3) true)
                (Tree.split
                  (Tree.witness (192 / 37) true)
                  (Tree.witness (-64 / 51) false)))
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.split
          (Tree.witness (-96 / 77) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-24 / 19) false)
              (Tree.witness (96 / 19) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 19) true)
                  (Tree.witness (31 / 192) false))
                (Tree.witness (-96 / 77) false))
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-64 / 51) false))))))
      (Tree.witness (-50000000 / 38852541) false)))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLLL : Exterior false true false (⟨(-1 / 4), (-7 / 32), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (1 / 8), (3 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-7 / 32), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (1 / 8), (3 / 16)⟩ : Box) 1 cover5LLRRRRRLRLRLRLLLLRLRLRRLLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRLRRLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (31 / 192) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (31 / 192) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-64 / 25) true)
                    (Tree.witness (96 / 19) true))
                  (Tree.split
                    (Tree.witness (1 / 6) false)
                    (Tree.split
                      (Tree.witness (31 / 192) false)
                      (Tree.split
                        (Tree.witness (96 / 19) true)
                        (Tree.witness (15679283 / 100000000) false))))))
              (Tree.witness (31 / 192) false))
            (Tree.witness (-64 / 25) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 6) false)
                (Tree.witness (192 / 37) true))
              (Tree.witness (1 / 6) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 155) false)
                  (Tree.witness (1 / 6) false))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (96 / 19) true)
                      (Tree.witness (-96 / 77) false))
                    (Tree.witness (192 / 37) true))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (192 / 37) true)
                        (Tree.witness (1 / 6) false))
                      (Tree.witness (-96 / 37) true))
                    (Tree.witness (96 / 19) true))))
              (Tree.split
                (Tree.witness (31 / 192) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-96 / 37) true)
                    (Tree.split
                      (Tree.witness (96 / 19) true)
                      (Tree.witness (-96 / 77) false)))
                  (Tree.witness (1 / 6) false))))))
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (1 / 6) false)
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-64 / 25) true)))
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
                      (Tree.witness (31 / 192) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.split
                            (Tree.witness (64 / 13) true)
                            (Tree.witness (31 / 192) false)))
                        (Tree.witness (15679283 / 100000000) false)))
                    (Tree.split
                      (Tree.witness (31 / 192) false)
                      (Tree.split
                        (Tree.witness (-115 / 192) true)
                        (Tree.witness (31 / 192) false))))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (15679283 / 100000000) false))))))
    (Tree.witness (31 / 192) false))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLLRLL : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (1 / 2), (9 / 16), (1 / 8), (3 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (1 / 2), (9 / 16), (1 / 8), (3 / 16)⟩ : Box) 3 cover5LLRRRRRLRLRLRLLLLRLRLRRLLRLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRLRRLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.witness (-96 / 77) false)
        (Tree.split
          (Tree.witness (-48 / 19) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-115 / 192) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (-64 / 51) false)
                  (Tree.witness (15679283 / 100000000) false))))
            (Tree.witness (-50000000 / 38852541) false)))))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLLRLR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (1 / 2), (9 / 16), (1 / 8), (3 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (1 / 2), (9 / 16), (1 / 8), (3 / 16)⟩ : Box) 3 cover5LLRRRRRLRLRLRLLLLRLRLRRLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLLRL : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (1 / 8), (3 / 16)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (1 / 8), (3 / 16)⟩ : Box) 2 = (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (1 / 2), (9 / 16), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (1 / 8), (3 / 16)⟩ : Box) 2 = (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (1 / 2), (9 / 16), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (1 / 8), (3 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLLRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLLRLR)

private def cover5LLRRRRRLRLRLRLLLLRLRLRRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-29 / 48) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 37) true)
              (Tree.split
                (Tree.witness (96 / 19) true)
                (Tree.split
                  (Tree.witness (1 / 6) false)
                  (Tree.witness (96 / 19) true))))
            (Tree.witness (192 / 37) true))
          (Tree.split
            (Tree.split
              (Tree.witness (31 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (96 / 19) true))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (96 / 19) true))))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.witness (1 / 6) false)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (15679283 / 100000000) false))))
          (Tree.witness (15679283 / 100000000) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (-24 / 19) false)
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLLRR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (1 / 8), (3 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (1 / 8), (3 / 16)⟩ : Box) 2 cover5LLRRRRRLRLRLRLLLLRLRLRRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLLR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (1 / 8), (3 / 16)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (1 / 8), (3 / 16)⟩ : Box) 1 = (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (1 / 8), (3 / 16)⟩ : Box) 1 = (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (1 / 8), (3 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLLRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLLRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (1 / 8), (3 / 16)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (1 / 8), (3 / 16)⟩ : Box) 0 = (⟨(-1 / 4), (-7 / 32), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (1 / 8), (3 / 16)⟩ : Box) 0 = (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (1 / 8), (3 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLLR)

public theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLL_checked : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (1 / 8), (3 / 16)⟩ : Box) := cover5LLRRRRRLRLRLRLLLLRLRLRRLL
private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLRTree : Tree :=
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
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.split
                          (Tree.witness (-50000000 / 18699419) true)
                          (Tree.witness (15679283 / 100000000) false)))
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
                          (Tree.witness (-50000000 / 18699419) true)
                          (Tree.split
                            (Tree.witness (-50000000 / 18699419) true)
                            (Tree.witness (25000000 / 5300587) true)))
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-50000000 / 18699419) true)
                          (Tree.witness (15679283 / 100000000) false))
                        (Tree.witness (-1638027 / 6250000) true)))))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-1638027 / 6250000) true)))))))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-25 / 96) true)
                (Tree.witness (15679283 / 100000000) false))))
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-50000000 / 18699419) true)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (-50000000 / 18699419) true))
                    (Tree.witness (-50000000 / 18699419) true)))))
            (Tree.witness (-50000000 / 18699419) true))))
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
                        (Tree.witness (-25 / 96) true))
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (-50000000 / 18699419) true)))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false))))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) 4 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLRTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLR_checked : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) := cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLLLLLLLTree : Tree :=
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
              (Tree.witness (25000000 / 5300587) true))))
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
    (Tree.witness (25000000 / 5300587) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLLLLLLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (9 / 16), (289 / 512), (1 / 4), (65 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (9 / 16), (289 / 512), (1 / 4), (65 / 256)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLLLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLLLLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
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
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-29 / 48) true))
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.witness (-50000000 / 18699419) true)
                        (Tree.witness (25000000 / 5300587) true))))))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true)))))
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
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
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
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (-60607241 / 100000000) true)))))))
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (25000000 / 5300587) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLLLLLLRLL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (289 / 512), (145 / 256), (1 / 4), (129 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (289 / 512), (145 / 256), (1 / 4), (129 / 512)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLLLLLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLLLLLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-60607241 / 100000000) true))))))
      (Tree.witness (-29 / 48) true))
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLLLLLLRLR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (289 / 512), (145 / 256), (1 / 4), (129 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (289 / 512), (145 / 256), (1 / 4), (129 / 512)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLLLLLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLLLLLLRL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (289 / 512), (145 / 256), (1 / 4), (129 / 512)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (289 / 512), (145 / 256), (1 / 4), (129 / 512)⟩ : Box) 0 = (⟨(-23 / 128), (-183 / 1024), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (289 / 512), (145 / 256), (1 / 4), (129 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (289 / 512), (145 / 256), (1 / 4), (129 / 512)⟩ : Box) 0 = (⟨(-183 / 1024), (-91 / 512), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (289 / 512), (145 / 256), (1 / 4), (129 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (289 / 512), (145 / 256), (1 / 4), (129 / 512)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLLLLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLLLLLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLLLLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLLLLLLRR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (289 / 512), (145 / 256), (129 / 512), (65 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (289 / 512), (145 / 256), (129 / 512), (65 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLLLLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLLLLLLR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (289 / 512), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (289 / 512), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) 4 = (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (289 / 512), (145 / 256), (1 / 4), (129 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (289 / 512), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) 4 = (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (289 / 512), (145 / 256), (129 / 512), (65 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (289 / 512), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLLLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLLLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLLLLLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) 3 = (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (9 / 16), (289 / 512), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) 3 = (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (289 / 512), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLLLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-17 / 64) true)
            (Tree.witness (-50000000 / 18699419) true))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.split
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
            (Tree.witness (-50000000 / 18699419) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-50000000 / 18699419) true))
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
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.witness (25000000 / 5300587) true)))))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-17 / 64) true)))
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLLLLLR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (261 / 512), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (261 / 512), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLLLLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) 2 = (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) 2 = (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (261 / 512), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLLLLRTree : Tree :=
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

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLLLLR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-199 / 512), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-199 / 512), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLLLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) 1 = (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) 1 = (⟨(-23 / 128), (-91 / 512), (-199 / 512), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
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
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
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
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (-60607241 / 100000000) true))))))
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
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLLLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) 0 = (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) 0 = (⟨(-91 / 512), (-45 / 256), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
      (Tree.witness (-17 / 64) true)
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (25000000 / 5300587) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (65 / 256), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (65 / 256), (33 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (33 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (33 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (33 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLLR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLL_checked : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (33 / 128)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRLLLLLTree : Tree :=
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
            (Tree.witness (-39 / 64) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.witness (-39 / 64) true))
      (Tree.witness (-17 / 64) true))
    (Tree.split
      (Tree.split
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
                  (Tree.witness (-39 / 64) true))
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
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-39 / 64) true))
                  (Tree.witness (-39 / 64) true)))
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
                    (Tree.witness (-60607241 / 100000000) true)))))
            (Tree.witness (-60607241 / 100000000) true)))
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
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.witness (-17 / 64) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRLLLLL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-193 / 512), (133 / 256), (267 / 512), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-193 / 512), (133 / 256), (267 / 512), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRLLLLRTree : Tree :=
  (Tree.split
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
          (Tree.witness (-17 / 64) true)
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
                (Tree.witness (-39 / 64) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true)))))
        (Tree.split
          (Tree.witness (-17 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRLLLLR : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-193 / 512), (267 / 512), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-193 / 512), (267 / 512), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRLLLL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-193 / 512), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-193 / 512), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) 2 = (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-193 / 512), (133 / 256), (267 / 512), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-193 / 512), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) 2 = (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-193 / 512), (267 / 512), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-193 / 512), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (192 / 41) true))
      (Tree.split
        (Tree.witness (-39 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-17 / 64) true)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.witness (-39 / 64) true)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.split
                (Tree.witness (-39 / 64) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.witness (192 / 41) true)))))
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-39 / 64) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-17 / 64) true)))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRLLLR : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-193 / 512), (-3 / 8), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-193 / 512), (-3 / 8), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRLLL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) 1 = (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-193 / 512), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) 1 = (⟨(-45 / 256), (-89 / 512), (-193 / 512), (-3 / 8), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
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
              (Tree.witness (-39 / 64) true)))))
      (Tree.witness (-39 / 64) true))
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
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRLLR : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-89 / 512), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRLL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) 0 = (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) 0 = (⟨(-89 / 512), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (192 / 41) true))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-17 / 64) true)
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-1638027 / 6250000) true)))))
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (192 / 41) true)))
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-39 / 64) true)
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-1638027 / 6250000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (69 / 256), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (69 / 256), (35 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (35 / 128)⟩ : Box) 4 = (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (35 / 128)⟩ : Box) 4 = (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (35 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRRLLLLLTree : Tree :=
  (Tree.split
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
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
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
              (Tree.witness (-39 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-39 / 64) true)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-1638027 / 6250000) true)))))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true)))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (5 / 32) false)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-39 / 64) true))))))
          (Tree.split
            (Tree.witness (-39 / 64) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-39 / 64) true))
                  (Tree.witness (-39 / 64) true))
                (Tree.witness (-59 / 96) true))))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.witness (-39 / 64) true)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (-39 / 64) true)
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRRLLLLL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-193 / 512), (133 / 256), (267 / 512), (151 / 256), (303 / 512), (17 / 64), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-193 / 512), (133 / 256), (267 / 512), (151 / 256), (303 / 512), (17 / 64), (69 / 256)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRRLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (5 / 32) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (15679283 / 100000000) false)))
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
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-39 / 64) true)
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (5 / 32) false))))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRRLLLLR : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-193 / 512), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-193 / 512), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRRLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRRLLLL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-193 / 512), (133 / 256), (267 / 512), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-193 / 512), (133 / 256), (267 / 512), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 3 = (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-193 / 512), (133 / 256), (267 / 512), (151 / 256), (303 / 512), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-193 / 512), (133 / 256), (267 / 512), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 3 = (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-193 / 512), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-193 / 512), (133 / 256), (267 / 512), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRRLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-39 / 64) true)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-17 / 64) true))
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
            (Tree.witness (-60607241 / 100000000) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.witness (-39 / 64) true))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-39 / 64) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-192 / 149) false)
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
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.witness (-39 / 64) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRRLLLR : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-193 / 512), (267 / 512), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-193 / 512), (267 / 512), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRRLLL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-193 / 512), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-193 / 512), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 2 = (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-193 / 512), (133 / 256), (267 / 512), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-193 / 512), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 2 = (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-193 / 512), (267 / 512), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-193 / 512), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRRLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRRLLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 41) true)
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
                      (Tree.witness (-39 / 64) true)
                      (Tree.witness (-1638027 / 6250000) true)))
                  (Tree.witness (-39 / 64) true))
                (Tree.witness (-39 / 64) true))
              (Tree.witness (-39 / 64) true))))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRRLLRLLL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (151 / 256), (303 / 512), (17 / 64), (137 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (151 / 256), (303 / 512), (17 / 64), (137 / 512)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRRLLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRRLLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-17 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-39 / 64) true))
              (Tree.witness (-39 / 64) true))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-1638027 / 6250000) true)))
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.witness (-60607241 / 100000000) true)))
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
                (Tree.witness (-39 / 64) true))
              (Tree.witness (-60607241 / 100000000) true))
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
        (Tree.witness (-39 / 64) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRRLLRLLR : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (151 / 256), (303 / 512), (137 / 512), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (151 / 256), (303 / 512), (137 / 512), (69 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRRLLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRRLLRLL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (151 / 256), (303 / 512), (17 / 64), (69 / 256)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-89 / 512), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (151 / 256), (303 / 512), (17 / 64), (69 / 256)⟩ : Box) 4 = (⟨(-45 / 256), (-89 / 512), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (151 / 256), (303 / 512), (17 / 64), (137 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-89 / 512), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (151 / 256), (303 / 512), (17 / 64), (69 / 256)⟩ : Box) 4 = (⟨(-45 / 256), (-89 / 512), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (151 / 256), (303 / 512), (137 / 512), (69 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-89 / 512), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (151 / 256), (303 / 512), (17 / 64), (69 / 256)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRRLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRRLLRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRRLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (5 / 32) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (192 / 41) true))
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-59 / 96) true)))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-39 / 64) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-59 / 96) true)
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.witness (-39 / 64) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRRLLRLRL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (17 / 64), (137 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (17 / 64), (137 / 512)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRRLLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRRLLRLRRLLTree : Tree :=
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
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-39 / 64) true)))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-39 / 64) true)))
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
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true)))))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-59 / 96) true))))
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRRLLRLRRLL : Exterior false true false (⟨(-45 / 256), (-179 / 1024), (-193 / 512), (-385 / 1024), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (137 / 512), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-179 / 1024), (-193 / 512), (-385 / 1024), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (137 / 512), (69 / 256)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRRLLRLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRRLLRLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.witness (-39 / 64) true))
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.witness (192 / 41) true))
          (Tree.split
            (Tree.witness (5 / 32) false)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-59 / 96) true))))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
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
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (192 / 41) true))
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
                  (Tree.witness (-59 / 96) true)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-59 / 96) true))
            (Tree.witness (-39 / 64) true))
          (Tree.witness (-59 / 96) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.witness (-17 / 64) true))))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-39 / 64) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true)))))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRRLLRLRRLR : Exterior false true false (⟨(-45 / 256), (-179 / 1024), (-385 / 1024), (-3 / 8), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (137 / 512), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-179 / 1024), (-385 / 1024), (-3 / 8), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (137 / 512), (69 / 256)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRRLLRLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRRLLRLRRL : Exterior false true false (⟨(-45 / 256), (-179 / 1024), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (137 / 512), (69 / 256)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-179 / 1024), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (137 / 512), (69 / 256)⟩ : Box) 1 = (⟨(-45 / 256), (-179 / 1024), (-193 / 512), (-385 / 1024), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (137 / 512), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-179 / 1024), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (137 / 512), (69 / 256)⟩ : Box) 1 = (⟨(-45 / 256), (-179 / 1024), (-385 / 1024), (-3 / 8), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (137 / 512), (69 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-179 / 1024), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (137 / 512), (69 / 256)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRRLLRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRRLLRLRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRRLLRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-39 / 64) true)))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-39 / 64) true)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-39 / 64) true)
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
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-39 / 64) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (-39 / 64) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRRLLRLRRR : Exterior false true false (⟨(-179 / 1024), (-89 / 512), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (137 / 512), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-179 / 1024), (-89 / 512), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (137 / 512), (69 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRRLLRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRRLLRLRR : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (137 / 512), (69 / 256)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-89 / 512), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (137 / 512), (69 / 256)⟩ : Box) 0 = (⟨(-45 / 256), (-179 / 1024), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (137 / 512), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-89 / 512), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (137 / 512), (69 / 256)⟩ : Box) 0 = (⟨(-179 / 1024), (-89 / 512), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (137 / 512), (69 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-89 / 512), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (137 / 512), (69 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRRLLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRRLLRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRRLLRLR : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-89 / 512), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 4 = (⟨(-45 / 256), (-89 / 512), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (17 / 64), (137 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-89 / 512), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 4 = (⟨(-45 / 256), (-89 / 512), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (137 / 512), (69 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-89 / 512), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRRLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRRLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRRLLRL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-89 / 512), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 3 = (⟨(-45 / 256), (-89 / 512), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (151 / 256), (303 / 512), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-89 / 512), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 3 = (⟨(-45 / 256), (-89 / 512), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-89 / 512), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRRLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRRLLRRTree : Tree :=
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
            (Tree.witness (-39 / 64) true))
          (Tree.witness (-39 / 64) true))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-39 / 64) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-59 / 96) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-48 / 37) false)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-48 / 37) false)
                  (Tree.witness (-39 / 64) true)))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-59 / 96) true))
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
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
                          (Tree.witness (-1638027 / 6250000) true)))
                      (Tree.witness (-60607241 / 100000000) true)))
                  (Tree.witness (-39 / 64) true))))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-17 / 64) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-17 / 64) true)))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRRLLRR : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-193 / 512), (-3 / 8), (267 / 512), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-193 / 512), (-3 / 8), (267 / 512), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRRLLR : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-193 / 512), (-3 / 8), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-89 / 512), (-193 / 512), (-3 / 8), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 2 = (⟨(-45 / 256), (-89 / 512), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-89 / 512), (-193 / 512), (-3 / 8), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 2 = (⟨(-45 / 256), (-89 / 512), (-193 / 512), (-3 / 8), (267 / 512), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-89 / 512), (-193 / 512), (-3 / 8), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRRLL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 1 = (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-193 / 512), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 1 = (⟨(-45 / 256), (-89 / 512), (-193 / 512), (-3 / 8), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (5 / 32) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-17 / 64) true))))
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
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-39 / 64) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (-39 / 64) true)))))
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
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-39 / 64) true))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (-39 / 64) true)
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.split
                (Tree.witness (5 / 32) false)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (15679283 / 100000000) false))))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRRLR : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-89 / 512), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 0 = (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 0 = (⟨(-89 / 512), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRRRLTree : Tree :=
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
                    (Tree.witness (-39 / 64) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-17 / 64) true)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-1638027 / 6250000) true)))))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.split
                  (Tree.witness (-39 / 64) true)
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
                    (Tree.split
                      (Tree.witness (-17 / 64) true)
                      (Tree.witness (-39 / 64) true))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (-59 / 96) true)))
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
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))))))
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRRRL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (69 / 256), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (69 / 256), (35 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.witness (-17 / 64) true)
      (Tree.split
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
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-1638027 / 6250000) true))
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
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-59 / 96) true)))
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.witness (-59 / 96) true)))
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRRRR : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (69 / 256), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-89 / 512), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (69 / 256), (35 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (69 / 256), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (69 / 256), (35 / 128)⟩ : Box) 0 = (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (69 / 256), (35 / 128)⟩ : Box) 0 = (⟨(-89 / 512), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (69 / 256), (35 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 4 = (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 4 = (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 3 = (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 3 = (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRRR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRR_checked : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRR

end CFM.Six.PhaseCover
