module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover3RLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-49 / 64) true)
            (Tree.witness (19 / 96) false))
          (Tree.witness (13 / 64) false))
        (Tree.split
          (Tree.witness (-145 / 192) true)
          (Tree.split
            (Tree.witness (-151 / 192) true)
            (Tree.split
              (Tree.witness (5 / 24) false)
              (Tree.witness (-157 / 192) true)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-51 / 64) true)
            (Tree.witness (19 / 96) false))
          (Tree.witness (5 / 24) false))
        (Tree.split
          (Tree.witness (-77 / 96) true)
          (Tree.split
            (Tree.witness (-161 / 192) true)
            (Tree.split
              (Tree.witness (7 / 32) false)
              (Tree.witness (-89 / 96) true))))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-151 / 192) true)
            (Tree.split
              (Tree.witness (-27 / 32) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-96 / 59) false)
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.split
                              (Tree.witness (-64 / 17) true)
                              (Tree.witness (-179 / 192) true))
                            (Tree.witness (-169 / 192) true))
                          (Tree.witness (-15 / 16) true))
                        (Tree.witness (-192 / 49) true)))
                    (Tree.witness (-15 / 16) true))
                  (Tree.split
                    (Tree.witness (-96 / 59) false)
                    (Tree.witness (-91 / 96) true)))
                (Tree.witness (-181 / 192) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-167 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-43 / 48) true)
                    (Tree.witness (9 / 32) false))
                  (Tree.witness (-175 / 192) true))
                (Tree.witness (-23 / 24) true)))
            (Tree.witness (-175 / 192) true)))
        (Tree.witness (-7 / 8) true))
      (Tree.witness (-57 / 64) true)))

private theorem cover3RLRL : Exterior true false false (⟨(0), (1), (-1), (0), (0), (1), (-1), (0), (-1), (1)⟩ : Box) :=
  check_sound true false false (⟨(0), (1), (-1), (0), (0), (1), (-1), (0), (-1), (1)⟩ : Box) 4 cover3RLRLTree (by decide +kernel)

public theorem cover3RLRL_checked : Exterior true false false (⟨(0), (1), (-1), (0), (0), (1), (-1), (0), (-1), (1)⟩ : Box) := cover3RLRL
private def cover5LLRRLRLLLRRLLLLTree : Tree :=
  (Tree.witness (41 / 192) false)

private theorem cover5LLRRLRLLLRRLLLL : Exterior false true false (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) 0 cover5LLRRLRLLLRRLLLLTree (by decide +kernel)

private def cover5LLRRLRLLLRRLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (43 / 192) false)
        (Tree.witness (-43 / 192) true))
      (Tree.split
        (Tree.witness (3 / 16) false)
        (Tree.witness (-41 / 192) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-2) true)
        (Tree.split
          (Tree.witness (-1 / 4) true)
          (Tree.split
            (Tree.witness (-15 / 64) true)
            (Tree.split
              (Tree.witness (-15 / 64) true)
              (Tree.witness (-64 / 31) true)))))
      (Tree.witness (-32 / 15) true)))

private theorem cover5LLRRLRLLLRRLLLRLL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1), (-7 / 8), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-1), (-7 / 8), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 2 cover5LLRRLRLLLRRLLLRLLTree (by decide +kernel)

private def cover5LLRRLRLLLRRLLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (13 / 64) false)
      (Tree.split
        (Tree.witness (-7 / 32) true)
        (Tree.split
          (Tree.witness (-41 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-7 / 32) true)
              (Tree.witness (3 / 16) false))
            (Tree.split
              (Tree.witness (-15 / 64) true)
              (Tree.witness (3 / 16) false))))))
    (Tree.split
      (Tree.witness (35 / 192) false)
      (Tree.split
        (Tree.witness (-19 / 96) true)
        (Tree.witness (35 / 192) false))))

private theorem cover5LLRRLRLLLRRLLLRLRL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-7 / 8), (-3 / 4), (0), (1 / 8), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-7 / 8), (-3 / 4), (0), (1 / 8), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 3 cover5LLRRLRLLLRRLLLRLRLTree (by decide +kernel)

private def cover5LLRRLRLLLRRLLLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 31) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (37 / 192) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (13 / 64) false)
                      (Tree.witness (-96 / 47) true))
                    (Tree.split
                      (Tree.witness (13 / 64) false)
                      (Tree.witness (-192 / 91) true)))
                  (Tree.witness (3 / 16) false)))
              (Tree.witness (37 / 192) false))
            (Tree.witness (-96 / 47) true)))
        (Tree.witness (3 / 16) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-11 / 48) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-15 / 64) true)
                  (Tree.witness (37 / 192) false))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-192 / 91) true)
                (Tree.witness (-1638027 / 6250000) true)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (35 / 192) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-192 / 91) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-1 / 4) true)
              (Tree.split
                (Tree.witness (17 / 96) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (3 / 16) false)
                (Tree.witness (-1638027 / 6250000) true)))))))
    (Tree.split
      (Tree.witness (37 / 192) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-5 / 24) true)
            (Tree.witness (-192 / 91) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (37 / 192) false)
                (Tree.witness (-49 / 192) true))
              (Tree.witness (37 / 192) false))
            (Tree.witness (-192 / 89) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (3 / 16) false)
            (Tree.witness (-192 / 91) true))
          (Tree.witness (37 / 192) false)))))

private theorem cover5LLRRLRLLLRRLLLRLRR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-7 / 8), (-3 / 4), (1 / 8), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-7 / 8), (-3 / 4), (1 / 8), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 3 cover5LLRRLRLLLRRLLLRLRRTree (by decide +kernel)


private theorem cover5LLRRLRLLLRRLLLRLR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-7 / 8), (-3 / 4), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-7 / 8), (-3 / 4), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 2 = (⟨(-1 / 4), (-1 / 8), (-7 / 8), (-3 / 4), (0), (1 / 8), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-7 / 8), (-3 / 4), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 2 = (⟨(-1 / 4), (-1 / 8), (-7 / 8), (-3 / 4), (1 / 8), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-7 / 8), (-3 / 4), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 2 (hl.symm ▸ cover5LLRRLRLLLRRLLLRLRL) (hr.symm ▸ cover5LLRRLRLLLRRLLLRLRR)


private theorem cover5LLRRLRLLLRRLLLRL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 1 = (⟨(-1 / 4), (-1 / 8), (-1), (-7 / 8), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 1 = (⟨(-1 / 4), (-1 / 8), (-7 / 8), (-3 / 4), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 1 (hl.symm ▸ cover5LLRRLRLLLRRLLLRLL) (hr.symm ▸ cover5LLRRLRLLLRRLLLRLR)

private def cover5LLRRLRLLLRRLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (3 / 16) false)
      (Tree.split
        (Tree.split
          (Tree.witness (11 / 64) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 23) true)
              (Tree.split
                (Tree.witness (3 / 16) false)
                (Tree.witness (-64 / 31) true)))
            (Tree.witness (1 / 6) false)))
        (Tree.witness (17 / 96) false)))
    (Tree.split
      (Tree.witness (17 / 96) false)
      (Tree.split
        (Tree.split
          (Tree.witness (31 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (11 / 64) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (1 / 6) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (11 / 64) false)))
              (Tree.witness (11 / 64) false))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (1 / 6) false))))

private theorem cover5LLRRLRLLLRRLLLRR : Exterior false true false (⟨(-1 / 8), (0), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (0), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 1 cover5LLRRLRLLLRRLLLRRTree (by decide +kernel)


private theorem cover5LLRRLRLLLRRLLLR : Exterior false true false (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 0 = (⟨(-1 / 4), (-1 / 8), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 0 = (⟨(-1 / 8), (0), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 0 (hl.symm ▸ cover5LLRRLRLLLRRLLLRL) (hr.symm ▸ cover5LLRRLRLLLRRLLLRR)


private theorem cover5LLRRLRLLLRRLLL : Exterior false true false (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) 4 = (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) 4 = (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) 4 (hl.symm ▸ cover5LLRRLRLLLRRLLLL) (hr.symm ▸ cover5LLRRLRLLLRRLLLR)

private def cover5LLRRLRLLLRRLLRTree : Tree :=
  (Tree.witness (13 / 64) false)

private theorem cover5LLRRLRLLLRRLLR : Exterior false true false (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) 4 cover5LLRRLRLLLRRLLRTree (by decide +kernel)


private theorem cover5LLRRLRLLLRRLL : Exterior false true false (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 = (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 = (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 (hl.symm ▸ cover5LLRRLRLLLRRLLL) (hr.symm ▸ cover5LLRRLRLLLRRLLR)

private def cover5LLRRLRLLLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-2) true)
      (Tree.split
        (Tree.witness (-32 / 15) true)
        (Tree.witness (-192 / 89) true)))
    (Tree.split
      (Tree.witness (5 / 24) false)
      (Tree.witness (-96 / 43) true)))

private theorem cover5LLRRLRLLLRRLR : Exterior false true false (⟨(-1 / 4), (0), (-1), (-3 / 4), (1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (0), (-1), (-3 / 4), (1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 cover5LLRRLRLLLRRLRTree (by decide +kernel)


private theorem cover5LLRRLRLLLRRL : Exterior false true false (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 = (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 = (⟨(-1 / 4), (0), (-1), (-3 / 4), (1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 (hl.symm ▸ cover5LLRRLRLLLRRLL) (hr.symm ▸ cover5LLRRLRLLLRRLR)

private def cover5LLRRLRLLLRRRLLLTree : Tree :=
  (Tree.witness (37 / 192) false)

private theorem cover5LLRRLRLLLRRRLLL : Exterior false true false (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) 0 cover5LLRRLRLLLRRRLLLTree (by decide +kernel)

private def cover5LLRRLRLLLRRRLLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (37 / 192) false)
      (Tree.split
        (Tree.witness (8) true)
        (Tree.split
          (Tree.split
            (Tree.witness (37 / 192) false)
            (Tree.split
              (Tree.witness (8) true)
              (Tree.witness (35 / 192) false)))
          (Tree.witness (8) true))))
    (Tree.witness (13 / 64) false))

private theorem cover5LLRRLRLLLRRRLLRLLL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (0), (1 / 8), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (0), (1 / 8), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 3 cover5LLRRLRLLLRRRLLRLLLTree (by decide +kernel)

private def cover5LLRRLRLLLRRRLLRLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (3 / 16) false)
            (Tree.split
              (Tree.witness (8) true)
              (Tree.witness (35 / 192) false)))
          (Tree.witness (3 / 16) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-97 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 91) true)
                (Tree.split
                  (Tree.witness (96 / 13) true)
                  (Tree.witness (-31 / 64) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (3 / 16) false)
                  (Tree.witness (-95 / 192) true))
                (Tree.split
                  (Tree.witness (3 / 16) false)
                  (Tree.witness (-33 / 64) true)))))
          (Tree.split
            (Tree.witness (3 / 16) false)
            (Tree.split
              (Tree.witness (-32 / 15) true)
              (Tree.witness (35 / 192) false)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (3 / 16) false)
            (Tree.witness (192 / 23) true))
          (Tree.witness (35 / 192) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-17 / 32) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 23) true)
                  (Tree.witness (-49 / 96) true))
                (Tree.witness (-31 / 64) true))
              (Tree.witness (-1 / 2) true)))
          (Tree.split
            (Tree.witness (-13 / 24) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (3 / 16) false)
                  (Tree.witness (-32 / 15) true))
                (Tree.split
                  (Tree.witness (3 / 16) false)
                  (Tree.witness (-101 / 192) true)))
              (Tree.witness (17 / 96) false))))))
    (Tree.witness (17 / 96) false))

private theorem cover5LLRRLRLLLRRRLLRLLRLL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (1 / 8), (1 / 4), (0), (1 / 8), (-1 / 4), (-1 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (1 / 8), (1 / 4), (0), (1 / 8), (-1 / 4), (-1 / 8)⟩ : Box) 0 cover5LLRRLRLLLRRRLLRLLRLLTree (by decide +kernel)

private def cover5LLRRLRLLLRRRLLRLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1 / 4) true)
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 13) true)
              (Tree.witness (3 / 16) false))
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 89) true)
                (Tree.split
                  (Tree.witness (64 / 9) true)
                  (Tree.witness (-32 / 15) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (19 / 96) false)
                  (Tree.witness (-192 / 91) true))
                (Tree.split
                  (Tree.witness (37 / 192) false)
                  (Tree.witness (-24 / 11) true))))
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.split
        (Tree.witness (8) true)
        (Tree.split
          (Tree.witness (64 / 9) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 25) true)
                  (Tree.split
                    (Tree.witness (96 / 13) true)
                    (Tree.split
                      (Tree.witness (-192 / 89) true)
                      (Tree.witness (64 / 9) true))))
                (Tree.witness (192 / 25) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (3 / 16) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (3 / 16) false)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.witness (3 / 16) false)))
                (Tree.witness (48 / 7) true)))
            (Tree.witness (-1638027 / 6250000) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (17 / 96) false)
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.witness (19 / 96) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (1 / 6) false))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.witness (17 / 96) false)
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 25) true)
          (Tree.witness (35 / 192) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (17 / 96) false)
                  (Tree.witness (-47 / 96) true))
                (Tree.witness (-41 / 96) true))
              (Tree.witness (-85 / 192) true))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.witness (11 / 64) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (48 / 7) true))
              (Tree.witness (1 / 6) false)))))))

private theorem cover5LLRRLRLLLRRRLLRLLRLR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (1 / 8), (1 / 4), (0), (1 / 8), (-1 / 8), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (1 / 8), (1 / 4), (0), (1 / 8), (-1 / 8), (0)⟩ : Box) 0 cover5LLRRLRLLLRRRLLRLLRLRTree (by decide +kernel)


private theorem cover5LLRRLRLLLRRRLLRLLRL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (1 / 8), (1 / 4), (0), (1 / 8), (-1 / 4), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (1 / 8), (1 / 4), (0), (1 / 8), (-1 / 4), (0)⟩ : Box) 4 = (⟨(-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (1 / 8), (1 / 4), (0), (1 / 8), (-1 / 4), (-1 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (1 / 8), (1 / 4), (0), (1 / 8), (-1 / 4), (0)⟩ : Box) 4 = (⟨(-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (1 / 8), (1 / 4), (0), (1 / 8), (-1 / 8), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (1 / 8), (1 / 4), (0), (1 / 8), (-1 / 4), (0)⟩ : Box) 4 (hl.symm ▸ cover5LLRRLRLLLRRRLLRLLRLL) (hr.symm ▸ cover5LLRRLRLLLRRRLLRLLRLR)

private def cover5LLRRLRLLLRRRLLRLLRRTree : Tree :=
  (Tree.split
    (Tree.witness (35 / 192) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (3 / 16) false)
              (Tree.witness (-23 / 96) true))
            (Tree.witness (3 / 16) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 29) true)
                (Tree.witness (35 / 192) false))
              (Tree.split
                (Tree.witness (-47 / 192) true)
                (Tree.split
                  (Tree.witness (-49 / 192) true)
                  (Tree.split
                    (Tree.witness (-23 / 96) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (37 / 192) false))))))
            (Tree.split
              (Tree.witness (35 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-11 / 48) true)
                  (Tree.split
                    (Tree.witness (-43 / 192) true)
                    (Tree.witness (-24 / 11) true)))
                (Tree.witness (35 / 192) false)))))
        (Tree.split
          (Tree.split
            (Tree.witness (48 / 7) true)
            (Tree.witness (35 / 192) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (3 / 16) false)
                    (Tree.witness (-24 / 11) true))
                  (Tree.split
                    (Tree.witness (3 / 16) false)
                    (Tree.split
                      (Tree.witness (64 / 9) true)
                      (Tree.witness (35 / 192) false))))
                (Tree.witness (17 / 96) false))
              (Tree.split
                (Tree.witness (32 / 5) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (48 / 7) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (3 / 16) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (37 / 192) false)))
                  (Tree.witness (192 / 29) true))))
            (Tree.split
              (Tree.witness (17 / 96) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (37 / 192) false)
                    (Tree.witness (-192 / 85) true))
                  (Tree.split
                    (Tree.witness (3 / 16) false)
                    (Tree.split
                      (Tree.witness (192 / 29) true)
                      (Tree.witness (35 / 192) false))))
                (Tree.witness (17 / 96) false))))))
      (Tree.witness (35 / 192) false)))

private theorem cover5LLRRLRLLLRRRLLRLLRR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (1 / 8), (1 / 4), (1 / 8), (1 / 4), (-1 / 4), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (1 / 8), (1 / 4), (1 / 8), (1 / 4), (-1 / 4), (0)⟩ : Box) 4 cover5LLRRLRLLLRRRLLRLLRRTree (by decide +kernel)


private theorem cover5LLRRLRLLLRRRLLRLLR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (1 / 8), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (1 / 8), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 3 = (⟨(-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (1 / 8), (1 / 4), (0), (1 / 8), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (1 / 8), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 3 = (⟨(-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (1 / 8), (1 / 4), (1 / 8), (1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (1 / 8), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 3 (hl.symm ▸ cover5LLRRLRLLLRRRLLRLLRL) (hr.symm ▸ cover5LLRRLRLLLRRRLLRLLRR)


private theorem cover5LLRRLRLLLRRRLLRLL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 2 = (⟨(-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (0), (1 / 8), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 2 = (⟨(-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (1 / 8), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 2 (hl.symm ▸ cover5LLRRLRLLLRRRLLRLLL) (hr.symm ▸ cover5LLRRLRLLLRRRLLRLLR)

private def cover5LLRRLRLLLRRRLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192 / 23) true)
      (Tree.split
        (Tree.witness (17 / 96) false)
        (Tree.witness (64 / 9) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 23) true)
              (Tree.split
                (Tree.witness (-33 / 64) true)
                (Tree.split
                  (Tree.witness (-9 / 16) true)
                  (Tree.split
                    (Tree.witness (192 / 25) true)
                    (Tree.witness (-13 / 24) true)))))
            (Tree.witness (8) true))
          (Tree.witness (1 / 6) false))
        (Tree.split
          (Tree.witness (192 / 25) true)
          (Tree.split
            (Tree.split
              (Tree.witness (8) true)
              (Tree.split
                (Tree.witness (-27 / 64) true)
                (Tree.split
                  (Tree.witness (1 / 6) false)
                  (Tree.witness (48 / 7) true))))
            (Tree.witness (192 / 25) true))))
      (Tree.split
        (Tree.witness (35 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 9) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (96 / 13) true)
                    (Tree.witness (11 / 64) false))
                  (Tree.witness (64 / 9) true))
                (Tree.split
                  (Tree.witness (17 / 96) false)
                  (Tree.split
                    (Tree.witness (48 / 7) true)
                    (Tree.witness (11 / 64) false)))))
            (Tree.witness (64 / 9) true))
          (Tree.witness (11 / 64) false)))))

private theorem cover5LLRRLRLLLRRRLLRLR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 2 cover5LLRRLRLLLRRRLLRLRTree (by decide +kernel)


private theorem cover5LLRRLRLLLRRRLLRL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 1 = (⟨(-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 1 = (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 1 (hl.symm ▸ cover5LLRRLRLLLRRRLLRLL) (hr.symm ▸ cover5LLRRLRLLLRRRLLRLR)

private def cover5LLRRLRLLLRRRLLRRTree : Tree :=
  (Tree.witness (1 / 6) false)

private theorem cover5LLRRLRLLLRRRLLRR : Exterior false true false (⟨(-1 / 8), (0), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (0), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 1 cover5LLRRLRLLLRRRLLRRTree (by decide +kernel)


private theorem cover5LLRRLRLLLRRRLLR : Exterior false true false (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 0 = (⟨(-1 / 4), (-1 / 8), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 0 = (⟨(-1 / 8), (0), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 0 (hl.symm ▸ cover5LLRRLRLLLRRRLLRL) (hr.symm ▸ cover5LLRRLRLLLRRRLLRR)


private theorem cover5LLRRLRLLLRRRLL : Exterior false true false (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) 4 = (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) 4 = (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) 4 (hl.symm ▸ cover5LLRRLRLLLRRRLLL) (hr.symm ▸ cover5LLRRLRLLLRRRLLR)

private def cover5LLRRLRLLLRRRLRTree : Tree :=
  (Tree.witness (17 / 96) false)

private theorem cover5LLRRLRLLLRRRLR : Exterior false true false (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) 4 cover5LLRRLRLLLRRRLRTree (by decide +kernel)


private theorem cover5LLRRLRLLLRRRL : Exterior false true false (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 = (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 = (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 (hl.symm ▸ cover5LLRRLRLLLRRRLL) (hr.symm ▸ cover5LLRRLRLLLRRRLR)

private def cover5LLRRLRLLLRRRRLLTree : Tree :=
  (Tree.witness (-9 / 16) true)

private theorem cover5LLRRLRLLLRRRRLL : Exterior false true false (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) 0 cover5LLRRLRLLLRRRRLLTree (by decide +kernel)

private def cover5LLRRLRLLLRRRRLRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-64 / 31) true)
        (Tree.witness (-17 / 32) true))
      (Tree.witness (-103 / 192) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-64 / 29) true))
          (Tree.witness (-32 / 15) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-83 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 89) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-31 / 64) true)
                      (Tree.split
                        (Tree.witness (-101 / 192) true)
                        (Tree.witness (64 / 9) true)))
                    (Tree.witness (-101 / 192) true)))
                (Tree.split
                  (Tree.witness (-24 / 11) true)
                  (Tree.witness (-33 / 64) true)))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-11 / 24) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-85 / 192) true)
            (Tree.split
              (Tree.witness (-32 / 15) true)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-91 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-91 / 192) true)
            (Tree.split
              (Tree.witness (-25 / 48) true)
              (Tree.split
                (Tree.witness (-59 / 192) true)
                (Tree.witness (-27 / 64) true))))
          (Tree.witness (-25 / 48) true)))))

private theorem cover5LLRRLRLLLRRRRLRLLLL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (1 / 4), (3 / 8), (0), (1 / 8), (-1 / 4), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (1 / 4), (3 / 8), (0), (1 / 8), (-1 / 4), (0)⟩ : Box) 4 cover5LLRRLRLLLRRRRLRLLLLTree (by decide +kernel)

private def cover5LLRRLRLLLRRRRLRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-192 / 89) true)
      (Tree.witness (35 / 192) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 89) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-24 / 11) true)
                (Tree.split
                  (Tree.witness (-32 / 15) true)
                  (Tree.split
                    (Tree.witness (35 / 192) false)
                    (Tree.witness (-35 / 64) true))))
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 29) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (48 / 7) true)
                      (Tree.split
                        (Tree.witness (-96 / 43) true)
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.witness (-64 / 29) true)))
                (Tree.split
                  (Tree.witness (-96 / 43) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-64 / 29) true)
                            (Tree.witness (48 / 7) true))
                          (Tree.witness (35 / 192) false))
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.split
                        (Tree.witness (35 / 192) false)
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.witness (35 / 192) false))))
                    (Tree.witness (-96 / 43) true)))))
            (Tree.split
              (Tree.witness (37 / 192) false)
              (Tree.split
                (Tree.witness (-192 / 85) true)
                (Tree.split
                  (Tree.witness (-64 / 29) true)
                  (Tree.split
                    (Tree.witness (35 / 192) false)
                    (Tree.witness (-64 / 29) true))))))
          (Tree.witness (-24 / 11) true)))
      (Tree.split
        (Tree.witness (-24 / 11) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (11 / 64) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (11 / 64) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (11 / 64) false))
                    (Tree.witness (-24 / 11) true))
                  (Tree.split
                    (Tree.witness (3 / 16) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-103 / 192) true)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (35 / 192) false))))
                (Tree.witness (1 / 6) false)))
            (Tree.witness (11 / 64) false))
          (Tree.witness (-64 / 29) true)))))

private theorem cover5LLRRLRLLLRRRRLRLLLR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (-1 / 4), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (-1 / 4), (0)⟩ : Box) 4 cover5LLRRLRLLLRRRRLRLLLRTree (by decide +kernel)


private theorem cover5LLRRLRLLLRRRRLRLLL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (1 / 4), (3 / 8), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (1 / 4), (3 / 8), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 3 = (⟨(-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (1 / 4), (3 / 8), (0), (1 / 8), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (1 / 4), (3 / 8), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 3 = (⟨(-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (1 / 4), (3 / 8), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 3 (hl.symm ▸ cover5LLRRLRLLLRRRRLRLLLL) (hr.symm ▸ cover5LLRRLRLLLRRRRLRLLLR)

private def cover5LLRRLRLLLRRRRLRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (-1 / 2) true)
    (Tree.witness (-32 / 15) true))

private theorem cover5LLRRLRLLLRRRRLRLLR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (3 / 8), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (3 / 8), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 3 cover5LLRRLRLLLRRRRLRLLRTree (by decide +kernel)


private theorem cover5LLRRLRLLLRRRRLRLL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 2 = (⟨(-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (1 / 4), (3 / 8), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 2 = (⟨(-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (3 / 8), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 2 (hl.symm ▸ cover5LLRRLRLLLRRRRLRLLL) (hr.symm ▸ cover5LLRRLRLLLRRRRLRLLR)

private def cover5LLRRLRLLLRRRRLRLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-35 / 64) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-89 / 192) true)
            (Tree.split
              (Tree.witness (-1 / 2) true)
              (Tree.split
                (Tree.witness (64 / 9) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (96 / 13) true)
                    (Tree.witness (-1 / 2) true))
                  (Tree.witness (-7 / 16) true)))))
          (Tree.witness (-49 / 96) true))
        (Tree.split
          (Tree.witness (96 / 13) true)
          (Tree.witness (-103 / 192) true)))
      (Tree.witness (-15 / 32) true)))

private theorem cover5LLRRLRLLLRRRRLRLRLL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (0), (1 / 8), (-1 / 4), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (0), (1 / 8), (-1 / 4), (0)⟩ : Box) 4 cover5LLRRLRLLLRRRRLRLRLLTree (by decide +kernel)

private def cover5LLRRLRLLLRRRRLRLRLRLTree : Tree :=
  (Tree.witness (-109 / 192) true)

private theorem cover5LLRRLRLLLRRRRLRLRLRL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (-1 / 4), (-1 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (-1 / 4), (-1 / 8)⟩ : Box) 0 cover5LLRRLRLLLRRRRLRLRLRLTree (by decide +kernel)

private def cover5LLRRLRLLLRRRRLRLRLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 7) true)
              (Tree.split
                (Tree.witness (-13 / 24) true)
                (Tree.witness (48 / 7) true)))
            (Tree.witness (-103 / 192) true))
          (Tree.split
            (Tree.witness (64 / 9) true)
            (Tree.witness (-107 / 192) true)))
        (Tree.witness (-101 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 9) true)
            (Tree.split
              (Tree.witness (192 / 29) true)
              (Tree.split
                (Tree.witness (-96 / 43) true)
                (Tree.witness (192 / 29) true))))
          (Tree.witness (48 / 7) true))
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 5) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-17 / 32) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-25 / 48) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-96 / 43) true)
                    (Tree.witness (192 / 29) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (32 / 5) true)
                      (Tree.witness (-49 / 96) true))
                    (Tree.witness (192 / 31) true))))))
          (Tree.split
            (Tree.witness (64 / 9) true)
            (Tree.split
              (Tree.witness (-33 / 64) true)
              (Tree.split
                (Tree.witness (-53 / 96) true)
                (Tree.witness (192 / 29) true)))))))
    (Tree.split
      (Tree.witness (37 / 192) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 29) true)
              (Tree.split
                (Tree.witness (17 / 96) false)
                (Tree.witness (32 / 5) true)))
            (Tree.witness (-192 / 85) true))
          (Tree.split
            (Tree.witness (192 / 29) true)
            (Tree.split
              (Tree.witness (32 / 5) true)
              (Tree.split
                (Tree.witness (3 / 16) false)
                (Tree.witness (192 / 31) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (35 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (17 / 96) false)
                (Tree.split
                  (Tree.witness (-16 / 7) true)
                  (Tree.witness (17 / 96) false)))
              (Tree.witness (17 / 96) false)))
          (Tree.split
            (Tree.witness (35 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-53 / 96) true)
                (Tree.split
                  (Tree.witness (192 / 29) true)
                  (Tree.witness (17 / 96) false)))
              (Tree.witness (17 / 96) false)))))))

private theorem cover5LLRRLRLLLRRRRLRLRLRRLLL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-5 / 8), (-9 / 16), (1 / 4), (5 / 16), (1 / 8), (1 / 4), (-1 / 8), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-5 / 8), (-9 / 16), (1 / 4), (5 / 16), (1 / 8), (1 / 4), (-1 / 8), (0)⟩ : Box) 3 cover5LLRRLRLLLRRRRLRLRLRRLLLTree (by decide +kernel)

private def cover5LLRRLRLLLRRRRLRLRLRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-9 / 16) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 29) true)
          (Tree.witness (-49 / 96) true))
        (Tree.witness (-25 / 48) true)))
    (Tree.split
      (Tree.witness (-9 / 16) true)
      (Tree.split
        (Tree.witness (-192 / 85) true)
        (Tree.split
          (Tree.witness (-64 / 29) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-35 / 64) true)
              (Tree.witness (-192 / 83) true))
            (Tree.witness (-55 / 96) true))))))

private theorem cover5LLRRLRLLLRRRRLRLRLRRLLR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-5 / 8), (-9 / 16), (5 / 16), (3 / 8), (1 / 8), (1 / 4), (-1 / 8), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-5 / 8), (-9 / 16), (5 / 16), (3 / 8), (1 / 8), (1 / 4), (-1 / 8), (0)⟩ : Box) 3 cover5LLRRLRLLLRRRRLRLRLRRLLRTree (by decide +kernel)


private theorem cover5LLRRLRLLLRRRRLRLRLRRLL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-5 / 8), (-9 / 16), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (-1 / 8), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-5 / 8), (-9 / 16), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (-1 / 8), (0)⟩ : Box) 2 = (⟨(-1 / 4), (-3 / 16), (-5 / 8), (-9 / 16), (1 / 4), (5 / 16), (1 / 8), (1 / 4), (-1 / 8), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-5 / 8), (-9 / 16), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (-1 / 8), (0)⟩ : Box) 2 = (⟨(-1 / 4), (-3 / 16), (-5 / 8), (-9 / 16), (5 / 16), (3 / 8), (1 / 8), (1 / 4), (-1 / 8), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-5 / 8), (-9 / 16), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (-1 / 8), (0)⟩ : Box) 2 (hl.symm ▸ cover5LLRRLRLLLRRRRLRLRLRRLLL) (hr.symm ▸ cover5LLRRLRLLLRRRRLRLRLRRLLR)

private def cover5LLRRLRLLLRRRRLRLRLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-53 / 96) true)
        (Tree.witness (64 / 9) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (35 / 192) false)
              (Tree.witness (-55 / 96) true))
            (Tree.witness (-55 / 96) true))
          (Tree.witness (-55 / 96) true))
        (Tree.split
          (Tree.witness (192 / 29) true)
          (Tree.split
            (Tree.split
              (Tree.witness (35 / 192) false)
              (Tree.split
                (Tree.witness (192 / 29) true)
                (Tree.witness (17 / 96) false)))
            (Tree.witness (48 / 7) true)))))
    (Tree.split
      (Tree.witness (-13 / 24) true)
      (Tree.split
        (Tree.witness (-113 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-103 / 192) true)
                (Tree.split
                  (Tree.witness (-55 / 96) true)
                  (Tree.witness (192 / 31) true)))
              (Tree.witness (-109 / 192) true))
            (Tree.witness (-9 / 16) true))
          (Tree.witness (-109 / 192) true)))))

private theorem cover5LLRRLRLLLRRRRLRLRLRRLR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-9 / 16), (-1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (-1 / 8), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-9 / 16), (-1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (-1 / 8), (0)⟩ : Box) 2 cover5LLRRLRLLLRRRRLRLRLRRLRTree (by decide +kernel)


private theorem cover5LLRRLRLLLRRRRLRLRLRRL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (-1 / 8), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (-1 / 8), (0)⟩ : Box) 1 = (⟨(-1 / 4), (-3 / 16), (-5 / 8), (-9 / 16), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (-1 / 8), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (-1 / 8), (0)⟩ : Box) 1 = (⟨(-1 / 4), (-3 / 16), (-9 / 16), (-1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (-1 / 8), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (-1 / 8), (0)⟩ : Box) 1 (hl.symm ▸ cover5LLRRLRLLLRRRRLRLRLRRLL) (hr.symm ▸ cover5LLRRLRLLLRRRRLRLRLRRLR)

private def cover5LLRRLRLLLRRRRLRLRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-107 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (35 / 192) false)
                (Tree.split
                  (Tree.witness (-25 / 48) true)
                  (Tree.witness (17 / 96) false)))
              (Tree.split
                (Tree.witness (35 / 192) false)
                (Tree.witness (-13 / 24) true)))
            (Tree.witness (31 / 192) false)))
        (Tree.witness (1 / 6) false))
      (Tree.witness (-13 / 24) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-37 / 64) true)
          (Tree.split
            (Tree.witness (32 / 5) true)
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (1 / 6) false))
      (Tree.witness (-55 / 96) true)))

private theorem cover5LLRRLRLLLRRRRLRLRLRRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (-1 / 8), (0)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (-1 / 8), (0)⟩ : Box) 1 cover5LLRRLRLLLRRRRLRLRLRRRTree (by decide +kernel)


private theorem cover5LLRRLRLLLRRRRLRLRLRR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (-1 / 8), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (-1 / 8), (0)⟩ : Box) 0 = (⟨(-1 / 4), (-3 / 16), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (-1 / 8), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (-1 / 8), (0)⟩ : Box) 0 = (⟨(-3 / 16), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (-1 / 8), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (-1 / 8), (0)⟩ : Box) 0 (hl.symm ▸ cover5LLRRLRLLLRRRRLRLRLRRL) (hr.symm ▸ cover5LLRRLRLLLRRRRLRLRLRRR)


private theorem cover5LLRRLRLLLRRRRLRLRLR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (-1 / 4), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (-1 / 4), (0)⟩ : Box) 4 = (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (-1 / 4), (-1 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (-1 / 4), (0)⟩ : Box) 4 = (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (-1 / 8), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (-1 / 4), (0)⟩ : Box) 4 (hl.symm ▸ cover5LLRRLRLLLRRRRLRLRLRL) (hr.symm ▸ cover5LLRRLRLLLRRRRLRLRLRR)


private theorem cover5LLRRLRLLLRRRRLRLRL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 3 = (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (0), (1 / 8), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 3 = (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 3 (hl.symm ▸ cover5LLRRLRLLLRRRRLRLRLL) (hr.symm ▸ cover5LLRRLRLLLRRRRLRLRLR)

private def cover5LLRRLRLLLRRRRLRLRRTree : Tree :=
  (Tree.witness (-13 / 24) true)

private theorem cover5LLRRLRLLLRRRRLRLRR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 3 cover5LLRRLRLLLRRRRLRLRRTree (by decide +kernel)


private theorem cover5LLRRLRLLLRRRRLRLR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 2 = (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 2 = (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 2 (hl.symm ▸ cover5LLRRLRLLLRRRRLRLRL) (hr.symm ▸ cover5LLRRLRLLLRRRRLRLRR)


private theorem cover5LLRRLRLLLRRRRLRL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 1 = (⟨(-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 1 = (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 1 (hl.symm ▸ cover5LLRRLRLLLRRRRLRLL) (hr.symm ▸ cover5LLRRLRLLLRRRRLRLR)

private def cover5LLRRLRLLLRRRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-107 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-91 / 192) true)
                  (Tree.witness (1 / 6) false))
                (Tree.witness (-25 / 48) true))
              (Tree.witness (-23 / 48) true))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (11 / 64) false))
      (Tree.witness (-35 / 64) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-17 / 32) true)
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (-37 / 64) true)))

private theorem cover5LLRRLRLLLRRRRLRR : Exterior false true false (⟨(-1 / 8), (0), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (0), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 1 cover5LLRRLRLLLRRRRLRRTree (by decide +kernel)


private theorem cover5LLRRLRLLLRRRRLR : Exterior false true false (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 0 = (⟨(-1 / 4), (-1 / 8), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 0 = (⟨(-1 / 8), (0), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 0 (hl.symm ▸ cover5LLRRLRLLLRRRRLRL) (hr.symm ▸ cover5LLRRLRLLLRRRRLRR)


private theorem cover5LLRRLRLLLRRRRL : Exterior false true false (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) 4 = (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) 4 = (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) 4 (hl.symm ▸ cover5LLRRLRLLLRRRRLL) (hr.symm ▸ cover5LLRRLRLLLRRRRLR)

private def cover5LLRRLRLLLRRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (19 / 96) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (17 / 96) false)
              (Tree.split
                (Tree.witness (-16 / 7) true)
                (Tree.witness (11 / 64) false)))
            (Tree.witness (1 / 6) false))
          (Tree.witness (-96 / 43) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (11 / 64) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (3 / 16) false)
                    (Tree.witness (-16 / 7) true))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (11 / 64) false)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (37 / 192) false)
                            (Tree.witness (32 / 5) true))
                          (Tree.witness (1 / 6) false)))
                      (Tree.witness (1 / 6) false))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-19 / 32) true)
                        (Tree.split
                          (Tree.split
                            (Tree.split
                              (Tree.split
                                (Tree.split
                                  (Tree.witness (-55 / 96) true)
                                  (Tree.split
                                    (Tree.split
                                      (Tree.witness (-192 / 85) true)
                                      (Tree.witness (32 / 5) true))
                                    (Tree.split
                                      (Tree.witness (3 / 16) false)
                                      (Tree.witness (-9 / 16) true))))
                                (Tree.witness (35 / 192) false))
                              (Tree.witness (-9 / 16) true))
                            (Tree.split
                              (Tree.split
                                (Tree.witness (-107 / 192) true)
                                (Tree.witness (35 / 192) false))
                              (Tree.witness (-7 / 12) true)))
                          (Tree.witness (-53 / 96) true)))
                      (Tree.witness (17 / 96) false))))
                (Tree.witness (31 / 192) false)))
            (Tree.witness (31 / 192) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 43) true)
                  (Tree.witness (-113 / 192) true))
                (Tree.witness (-19 / 32) true)))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-16 / 7) true)
                  (Tree.split
                    (Tree.witness (1 / 6) false)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.witness (15679283 / 100000000) false))))))
      (Tree.witness (17 / 96) false)))

private theorem cover5LLRRLRLLLRRRRR : Exterior false true false (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) 4 cover5LLRRLRLLLRRRRRTree (by decide +kernel)


private theorem cover5LLRRLRLLLRRRR : Exterior false true false (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 = (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 = (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 (hl.symm ▸ cover5LLRRLRLLLRRRRL) (hr.symm ▸ cover5LLRRLRLLLRRRRR)


private theorem cover5LLRRLRLLLRRR : Exterior false true false (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 = (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 = (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 (hl.symm ▸ cover5LLRRLRLLLRRRL) (hr.symm ▸ cover5LLRRLRLLLRRRR)


private theorem cover5LLRRLRLLLRR : Exterior false true false (⟨(-1 / 4), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 = (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 = (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 (hl.symm ▸ cover5LLRRLRLLLRRL) (hr.symm ▸ cover5LLRRLRLLLRRR)

public theorem cover5LLRRLRLLLRR_checked : Exterior false true false (⟨(-1 / 4), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := cover5LLRRLRLLLRR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRLTree : Tree :=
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
                (Tree.witness (-60607241 / 100000000) true))))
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
                      (Tree.split
                        (Tree.witness (-50000000 / 18699419) true)
                        (Tree.witness (-60607241 / 100000000) true)))
                    (Tree.witness (-50000000 / 18699419) true))
                  (Tree.witness (-50000000 / 18699419) true))))))
        (Tree.witness (-50000000 / 18699419) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.split
                      (Tree.witness (-50000000 / 38852541) false)
                      (Tree.split
                        (Tree.witness (-50000000 / 38852541) false)
                        (Tree.witness (-60607241 / 100000000) true))))
                  (Tree.witness (-50000000 / 18699419) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.witness (-50000000 / 38852541) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.witness (-50000000 / 18699419) true))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.witness (-50000000 / 18699419) true))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-50000000 / 18699419) true))))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.witness (-50000000 / 18699419) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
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
                (Tree.witness (-192 / 149) false))))
          (Tree.split
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.witness (-50000000 / 18699419) true))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-50000000 / 38852541) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-50000000 / 18699419) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true))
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
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.witness (-17 / 64) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLRLLLLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (33 / 64), (133 / 256), (73 / 128), (147 / 256), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (33 / 64), (133 / 256), (73 / 128), (147 / 256), (33 / 128), (67 / 256)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLRLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLRLLLLRTree : Tree :=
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
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (25000000 / 5300587) true))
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
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (-192 / 149) false))
              (Tree.witness (-50000000 / 18699419) true))
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-50000000 / 38852541) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLRLLLLR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (33 / 64), (133 / 256), (73 / 128), (147 / 256), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (33 / 64), (133 / 256), (73 / 128), (147 / 256), (33 / 128), (67 / 256)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLRLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLRLLLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (73 / 128), (147 / 256), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (73 / 128), (147 / 256), (33 / 128), (67 / 256)⟩ : Box) 1 = (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (33 / 64), (133 / 256), (73 / 128), (147 / 256), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (73 / 128), (147 / 256), (33 / 128), (67 / 256)⟩ : Box) 1 = (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (33 / 64), (133 / 256), (73 / 128), (147 / 256), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (73 / 128), (147 / 256), (33 / 128), (67 / 256)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLRLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLRLLLRTree : Tree :=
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
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))))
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
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLRLLLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (73 / 128), (147 / 256), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (73 / 128), (147 / 256), (33 / 128), (67 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLRLLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (73 / 128), (147 / 256), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (73 / 128), (147 / 256), (33 / 128), (67 / 256)⟩ : Box) 0 = (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (73 / 128), (147 / 256), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (73 / 128), (147 / 256), (33 / 128), (67 / 256)⟩ : Box) 0 = (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (73 / 128), (147 / 256), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (73 / 128), (147 / 256), (33 / 128), (67 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLRLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.witness (-17 / 64) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLRLLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (73 / 128), (147 / 256), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (73 / 128), (147 / 256), (67 / 256), (17 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLRLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (73 / 128), (147 / 256), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (73 / 128), (147 / 256), (33 / 128), (17 / 64)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (73 / 128), (147 / 256), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (73 / 128), (147 / 256), (33 / 128), (17 / 64)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (73 / 128), (147 / 256), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (73 / 128), (147 / 256), (33 / 128), (17 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLRLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-50000000 / 18699419) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-50000000 / 18699419) true))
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
                (Tree.witness (-192 / 149) false)))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 149) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-50000000 / 18699419) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-50000000 / 38852541) false))))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.witness (-50000000 / 18699419) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLRLRLLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (33 / 64), (133 / 256), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (33 / 64), (133 / 256), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLRLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLRLRLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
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
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-50000000 / 38852541) false))))))
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (-50000000 / 38852541) false)))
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
        (Tree.witness (-60607241 / 100000000) true)))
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
                  (Tree.witness (-192 / 149) false)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true)))))
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLRLRLLRLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (147 / 256), (295 / 512), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (147 / 256), (295 / 512), (33 / 128), (67 / 256)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLRLRLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLRLRLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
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
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.witness (-50000000 / 38852541) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-50000000 / 38852541) false))
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.witness (-192 / 149) false))
        (Tree.witness (-50000000 / 38852541) false)))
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
                      (Tree.witness (-50000000 / 38852541) false)
                      (Tree.witness (-1638027 / 6250000) true)))
                  (Tree.witness (-50000000 / 38852541) false)))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-60607241 / 100000000) true)))))
        (Tree.witness (-50000000 / 38852541) false))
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
                      (Tree.witness (-50000000 / 38852541) false)
                      (Tree.witness (-1638027 / 6250000) true)))
                  (Tree.witness (-50000000 / 38852541) false))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLRLRLLRLRL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (295 / 512), (37 / 64), (33 / 128), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (295 / 512), (37 / 64), (33 / 128), (133 / 512)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLRLRLLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLRLRLLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.witness (-17 / 64) true)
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
                (Tree.witness (192 / 41) true))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-1638027 / 6250000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLRLRLLRLRR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (295 / 512), (37 / 64), (133 / 512), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (295 / 512), (37 / 64), (133 / 512), (67 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLRLRLLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLRLRLLRLR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (295 / 512), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (295 / 512), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) 4 = (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (295 / 512), (37 / 64), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (295 / 512), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) 4 = (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (295 / 512), (37 / 64), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (295 / 512), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLRLRLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLRLRLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLRLRLLRL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) 3 = (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (147 / 256), (295 / 512), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) 3 = (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (295 / 512), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLRLRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLRLRLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLRLRLLRRTree : Tree :=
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
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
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
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-50000000 / 38852541) false))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLRLRLLRR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (265 / 512), (133 / 256), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (265 / 512), (133 / 256), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLRLRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLRLRLLR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (33 / 64), (133 / 256), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (33 / 64), (133 / 256), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) 2 = (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (33 / 64), (133 / 256), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) 2 = (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (265 / 512), (133 / 256), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (33 / 64), (133 / 256), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLRLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLRLRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLRLRLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) 1 = (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (33 / 64), (133 / 256), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) 1 = (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (33 / 64), (133 / 256), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLRLRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLRLRLRLTree : Tree :=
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
              (Tree.witness (-50000000 / 18699419) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-50000000 / 18699419) true))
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
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true))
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
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-50000000 / 18699419) true)))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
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
              (Tree.witness (-60607241 / 100000000) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLRLRLRL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (33 / 64), (133 / 256), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (33 / 64), (133 / 256), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLRLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLRLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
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
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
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
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-60607241 / 100000000) true))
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
                (Tree.witness (-60607241 / 100000000) true)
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
              (Tree.witness (-60607241 / 100000000) true))))))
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
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLRLRLRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (33 / 64), (133 / 256), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (33 / 64), (133 / 256), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLRLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLRLRLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) 1 = (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (33 / 64), (133 / 256), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) 1 = (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (33 / 64), (133 / 256), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLRLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLRLRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) 0 = (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) 0 = (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLRLRRTree : Tree :=
  (Tree.witness (-17 / 64) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLRLRR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (147 / 256), (37 / 64), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (147 / 256), (37 / 64), (67 / 256), (17 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLRLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (147 / 256), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (147 / 256), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (147 / 256), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (147 / 256), (37 / 64), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (147 / 256), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 3 = (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (73 / 128), (147 / 256), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 3 = (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (147 / 256), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLRRTree : Tree :=
  (Tree.split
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
                  (Tree.witness (-192 / 149) false)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-50000000 / 18699419) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-50000000 / 18699419) true))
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
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-50000000 / 18699419) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-50000000 / 18699419) true))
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
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-17 / 64) true))
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-17 / 64) true))))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLRR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (133 / 256), (67 / 128), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (133 / 256), (67 / 128), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 2 = (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 2 = (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (133 / 256), (67 / 128), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 1 = (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 1 = (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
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
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true)))))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-50000000 / 18699419) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) true)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) true)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (-50000000 / 18699419) true)))
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-60607241 / 100000000) true)))
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-50000000 / 18699419) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-50000000 / 18699419) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-99 / 256), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-99 / 256), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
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
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-60607241 / 100000000) true))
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
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRRRLL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (73 / 128), (147 / 256), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (73 / 128), (147 / 256), (33 / 128), (17 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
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
      (Tree.witness (-60607241 / 100000000) true))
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
            (Tree.witness (-17 / 64) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRRRLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (147 / 256), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (147 / 256), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRRRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 3 = (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (73 / 128), (147 / 256), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 3 = (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (147 / 256), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-17 / 64) true)
            (Tree.witness (-50000000 / 18699419) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-50000000 / 18699419) true))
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
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRRRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (133 / 256), (67 / 128), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (133 / 256), (67 / 128), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 2 = (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 2 = (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (133 / 256), (67 / 128), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 1 = (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-99 / 256), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 1 = (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 0 = (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 0 = (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLRR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLR_checked : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLR
private def cover7RLRLRLRRLRLRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (7 / 96) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-1 / 3) true)
            (Tree.split
              (Tree.witness (3 / 32) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (5 / 64) false)
                  (Tree.witness (-21 / 64) true))
                (Tree.witness (5 / 64) false))))
          (Tree.witness (1 / 16) false)))
      (Tree.witness (13 / 192) false))
    (Tree.split
      (Tree.split
        (Tree.witness (5 / 64) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1 / 3) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (17 / 192) false)
                  (Tree.witness (-71 / 192) true))
                (Tree.witness (17 / 192) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (1 / 12) false)
                  (Tree.split
                    (Tree.witness (-65 / 192) true)
                    (Tree.witness (1 / 12) false)))
                (Tree.witness (17 / 192) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (1 / 12) false)
                        (Tree.split
                          (Tree.witness (-17 / 24) true)
                          (Tree.witness (1 / 12) false)))
                      (Tree.witness (-139 / 192) true))
                    (Tree.witness (-139 / 192) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-23 / 64) true)
                      (Tree.split
                        (Tree.witness (-21 / 64) true)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-23 / 32) true)
                            (Tree.witness (-71 / 192) true))
                          (Tree.split
                            (Tree.witness (-17 / 24) true)
                            (Tree.witness (-23 / 64) true)))))
                    (Tree.split
                      (Tree.witness (-67 / 192) true)
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-47 / 64) true)
                            (Tree.witness (-17 / 48) true))
                          (Tree.witness (5 / 64) false))
                        (Tree.witness (-139 / 192) true)))))
                (Tree.split
                  (Tree.witness (5 / 64) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-17 / 48) true)
                      (Tree.split
                        (Tree.witness (-21 / 64) true)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (17 / 192) false)
                            (Tree.witness (-17 / 48) true))
                          (Tree.witness (17 / 192) false))))
                    (Tree.witness (7 / 96) false))))))
          (Tree.witness (13 / 192) false)))
      (Tree.witness (7 / 96) false)))

private theorem cover7RLRLRLRRLRLRLLLLL : Exterior false false false (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 2 cover7RLRLRLRRLRLRLLLLLTree (by decide +kernel)

private def cover7RLRLRLRRLRLRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (5 / 64) false)
            (Tree.witness (-37 / 48) true))
          (Tree.witness (-37 / 48) true))
        (Tree.split
          (Tree.witness (192 / 49) true)
          (Tree.split
            (Tree.witness (13 / 192) false)
            (Tree.witness (4) true))))
      (Tree.split
        (Tree.witness (13 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.witness (7 / 96) false)
            (Tree.witness (192 / 49) true))
          (Tree.witness (1 / 16) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (-49 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 25) true)
                (Tree.split
                  (Tree.witness (1 / 12) false)
                  (Tree.witness (48 / 13) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-145 / 192) true)
                  (Tree.split
                    (Tree.witness (96 / 25) true)
                    (Tree.witness (-71 / 96) true)))
                (Tree.split
                  (Tree.witness (-73 / 96) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (64 / 17) true)
                        (Tree.split
                          (Tree.witness (-137 / 192) true)
                          (Tree.split
                            (Tree.witness (-145 / 192) true)
                            (Tree.witness (48 / 13) true))))
                      (Tree.witness (-143 / 192) true))
                    (Tree.witness (-143 / 192) true)))))
            (Tree.witness (192 / 49) true))
          (Tree.split
            (Tree.split
              (Tree.witness (13 / 192) false)
              (Tree.witness (-49 / 64) true))
            (Tree.witness (-151 / 192) true))))
      (Tree.split
        (Tree.witness (-149 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (5 / 64) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-49 / 64) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (1 / 12) false)
                      (Tree.witness (48 / 13) true))
                    (Tree.witness (-71 / 96) true)))
                (Tree.witness (13 / 192) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 49) true)
                (Tree.witness (7 / 96) false))
              (Tree.witness (-149 / 192) true)))
          (Tree.witness (1 / 16) false)))))

private theorem cover7RLRLRLRRLRLRLLLLR : Exterior false false false (⟨(0), (1 / 8), (-1 / 8), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(0), (1 / 8), (-1 / 8), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 2 cover7RLRLRLRRLRLRLLLLRTree (by decide +kernel)


private theorem cover7RLRLRLRRLRLRLLLL : Exterior false false false (⟨(0), (1 / 8), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 8), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 1 = (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 8), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 1 = (⟨(0), (1 / 8), (-1 / 8), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1 / 8), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 1 (hl.symm ▸ cover7RLRLRLRRLRLRLLLLL) (hr.symm ▸ cover7RLRLRLRRLRLRLLLLR)

private def cover7RLRLRLRRLRLRLLLRTree : Tree :=
  (Tree.witness (11 / 192) false)

private theorem cover7RLRLRLRRLRLRLLLR : Exterior false false false (⟨(1 / 8), (1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(1 / 8), (1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 1 cover7RLRLRLRRLRLRLLLRTree (by decide +kernel)


private theorem cover7RLRLRLRRLRLRLLL : Exterior false false false (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 0 = (⟨(0), (1 / 8), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 0 = (⟨(1 / 8), (1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 0 (hl.symm ▸ cover7RLRLRLRRLRLRLLLL) (hr.symm ▸ cover7RLRLRLRRLRLRLLLR)

private def cover7RLRLRLRRLRLRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1 / 3) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-35 / 96) true)
            (Tree.split
              (Tree.witness (-3 / 8) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-65 / 192) true)
                  (Tree.witness (-1 / 3) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-35 / 96) true)
                      (Tree.witness (1 / 16) false))
                    (Tree.witness (-19 / 48) true))
                  (Tree.split
                    (Tree.witness (13 / 192) false)
                    (Tree.witness (-73 / 192) true))))))
          (Tree.witness (-77 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-17 / 48) true)
            (Tree.witness (13 / 192) false))
          (Tree.witness (-73 / 192) true))))
    (Tree.split
      (Tree.witness (192 / 127) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 127) false)
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 21) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 127) false)
                      (Tree.witness (-3 / 4) true))
                    (Tree.witness (192 / 125) false))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (7 / 96) false)
                        (Tree.witness (-73 / 96) true))
                      (Tree.witness (-73 / 96) true))
                    (Tree.witness (3 / 2) false))))
              (Tree.witness (64 / 17) true)))
          (Tree.witness (48 / 31) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (3 / 2) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (3 / 2) false)
                      (Tree.split
                        (Tree.witness (7 / 96) false)
                        (Tree.witness (192 / 53) true)))
                    (Tree.witness (32 / 21) false))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-11 / 32) true)
                        (Tree.witness (32 / 9) true))
                      (Tree.witness (1 / 16) false))
                    (Tree.witness (-65 / 192) true))))
              (Tree.witness (48 / 13) true))
            (Tree.split
              (Tree.split
                (Tree.witness (13 / 192) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (1 / 16) false)
                    (Tree.split
                      (Tree.witness (64 / 43) false)
                      (Tree.witness (5 / 96) false)))
                  (Tree.witness (11 / 192) false)))
              (Tree.split
                (Tree.witness (32 / 9) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-19 / 24) true)
                    (Tree.witness (48 / 13) true))
                  (Tree.witness (7 / 96) false)))))
          (Tree.witness (96 / 65) false)))))

private theorem cover7RLRLRLRRLRLRLLRL : Exterior false false false (⟨(0), (1 / 8), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) :=
  check_sound false false false (⟨(0), (1 / 8), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 1 cover7RLRLRLRRLRLRLLRLTree (by decide +kernel)

private def cover7RLRLRLRRLRLRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (11 / 192) false)
          (Tree.split
            (Tree.witness (-35 / 96) true)
            (Tree.witness (5 / 96) false)))
        (Tree.witness (11 / 192) false))
      (Tree.split
        (Tree.split
          (Tree.witness (11 / 192) false)
          (Tree.split
            (Tree.witness (-73 / 192) true)
            (Tree.witness (3 / 64) false)))
        (Tree.witness (11 / 192) false)))
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 127) false)
        (Tree.split
          (Tree.witness (5 / 96) false)
          (Tree.witness (192 / 125) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 16) false)
              (Tree.witness (-49 / 64) true))
            (Tree.witness (-143 / 192) true))
          (Tree.split
            (Tree.witness (192 / 127) false)
            (Tree.split
              (Tree.witness (3 / 64) false)
              (Tree.witness (32 / 21) false))))
        (Tree.split
          (Tree.witness (3 / 64) false)
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 16) false)
              (Tree.witness (64 / 43) false))
            (Tree.witness (7 / 192) false))))))

private theorem cover7RLRLRLRRLRLRLLRR : Exterior false false false (⟨(1 / 8), (1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) :=
  check_sound false false false (⟨(1 / 8), (1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 1 cover7RLRLRLRRLRLRLLRRTree (by decide +kernel)


private theorem cover7RLRLRLRRLRLRLLR : Exterior false false false (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 0 = (⟨(0), (1 / 8), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 0 = (⟨(1 / 8), (1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 0 (hl.symm ▸ cover7RLRLRLRRLRLRLLRL) (hr.symm ▸ cover7RLRLRLRRLRLRLLRR)


private theorem cover7RLRLRLRRLRLRLL : Exterior false false false (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 2), (1)⟩ : Box) 4 = (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 2), (1)⟩ : Box) 4 = (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 2), (1)⟩ : Box) 4 (hl.symm ▸ cover7RLRLRLRRLRLRLLL) (hr.symm ▸ cover7RLRLRLRRLRLRLLR)

private def cover7RLRLRLRRLRLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (1 / 16) false)
    (Tree.split
      (Tree.split
        (Tree.witness (-1 / 3) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 12) false)
              (Tree.witness (192 / 127) false))
            (Tree.witness (1 / 16) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (5 / 64) false)
                  (Tree.split
                    (Tree.witness (16 / 11) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (5 / 64) false)
                        (Tree.witness (32 / 9) true))
                      (Tree.witness (13 / 192) false))))
                (Tree.witness (5 / 96) false))
              (Tree.split
                (Tree.witness (96 / 67) false)
                (Tree.split
                  (Tree.witness (-17 / 48) true)
                  (Tree.witness (96 / 67) false))))
            (Tree.witness (13 / 192) false))))
      (Tree.witness (3 / 64) false)))

private theorem cover7RLRLRLRRLRLRLR : Exterior false false false (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound false false false (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 2), (1)⟩ : Box) 4 cover7RLRLRLRRLRLRLRTree (by decide +kernel)


private theorem cover7RLRLRLRRLRLRL : Exterior false false false (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 3 = (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 3 = (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 3 (hl.symm ▸ cover7RLRLRLRRLRLRLL) (hr.symm ▸ cover7RLRLRLRRLRLRLR)

public theorem cover7RLRLRLRRLRLRL_checked : Exterior false false false (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := cover7RLRLRLRRLRLRL

end CFM.Six.PhaseCover
