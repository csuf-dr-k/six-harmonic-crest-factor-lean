module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover2RLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-17 / 32) true)
          (Tree.split
            (Tree.witness (-31 / 64) true)
            (Tree.witness (-25 / 48) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-53 / 96) true)
              (Tree.split
                (Tree.witness (5 / 16) false)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 9) false)
                (Tree.split
                  (Tree.witness (-103 / 192) true)
                  (Tree.split
                    (Tree.witness (-101 / 192) true)
                    (Tree.witness (-95 / 192) true))))
              (Tree.witness (192 / 25) false))
            (Tree.witness (-109 / 192) true))))
      (Tree.witness (-17 / 32) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-95 / 192) true)
              (Tree.split
                (Tree.witness (16) false)
                (Tree.witness (-47 / 96) true)))
            (Tree.witness (-55 / 96) true))
          (Tree.split
            (Tree.witness (64 / 7) false)
            (Tree.split
              (Tree.witness (19 / 96) false)
              (Tree.split
                (Tree.witness (64 / 7) false)
                (Tree.split
                  (Tree.witness (17 / 96) false)
                  (Tree.witness (8) false))))))
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 9) false)
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (64 / 9) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (-13 / 24) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-49 / 96) true)
              (Tree.split
                (Tree.witness (-89 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-25 / 48) true)
                    (Tree.witness (-31 / 64) true))
                  (Tree.witness (-33 / 64) true))))
            (Tree.witness (-53 / 96) true)))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 25) false)
                (Tree.split
                  (Tree.witness (-55 / 96) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (48 / 7) false))))
              (Tree.witness (64 / 9) false))
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover2RLLLR : Exterior true false true (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true false true (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 cover2RLLLRTree (by decide +kernel)

public theorem cover2RLLLR_checked : Exterior true false true (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := cover2RLLLR
private def cover5LLRRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-55 / 96) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 91) true)
          (Tree.witness (-96 / 85) false))
        (Tree.split
          (Tree.witness (-32 / 15) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-53 / 96) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-192 / 167) false)
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-60607241 / 100000000) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-32 / 31) false)
              (Tree.witness (7 / 32) false))
            (Tree.witness (-24 / 23) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (7 / 32) false))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.witness (-19 / 32) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 167) false)
              (Tree.split
                (Tree.witness (5 / 24) false)
                (Tree.witness (-50000000 / 18699419) true)))
            (Tree.witness (-96 / 85) false))
          (Tree.witness (-192 / 163) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (19 / 96) false)
                (Tree.witness (-64 / 29) true))
              (Tree.witness (11 / 64) false))
            (Tree.split
              (Tree.witness (-192 / 161) false)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-50000000 / 18699419) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-192 / 161) false)
                  (Tree.witness (31 / 192) false)))
              (Tree.witness (1 / 6) false))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-50000000 / 38852541) false))))))))

private theorem cover5LLRRLRLR : Exterior false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) 3 cover5LLRRLRLRTree (by decide +kernel)

public theorem cover5LLRRLRLR_checked : Exterior false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) := cover5LLRRLRLR
private def cover5LLRRRRLLLLRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-43 / 192) true)
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-1 / 4) true)
            (Tree.split
              (Tree.witness (-49 / 192) true)
              (Tree.split
                (Tree.witness (-23 / 96) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (35 / 192) false)
                    (Tree.witness (-1638027 / 6250000) true))))))
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.split
      (Tree.witness (64 / 9) true)
      (Tree.split
        (Tree.witness (192 / 29) true)
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 29) true)
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 7) true)
                (Tree.split
                  (Tree.witness (192 / 29) true)
                  (Tree.split
                    (Tree.witness (17 / 96) false)
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.witness (48 / 7) true)))
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRLLLLRRLLLL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (0), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (0), (1 / 4)⟩ : Box) 1 cover5LLRRRRLLLLRRLLLLTree (by decide +kernel)

private def cover5LLRRRRLLLLRRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-23 / 96) true)
            (Tree.witness (1 / 6) false))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (35 / 192) false)
          (Tree.witness (-25 / 96) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-15 / 64) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (11 / 64) false)))
              (Tree.split
                (Tree.witness (17 / 96) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (31 / 192) false))))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 29) true)
        (Tree.split
          (Tree.witness (17 / 96) false)
          (Tree.witness (6) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 9) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (64 / 9) true))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 6) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.split
                (Tree.witness (31 / 192) false)
                (Tree.split
                  (Tree.witness (192 / 29) true)
                  (Tree.witness (15679283 / 100000000) false))))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (192 / 31) true)
                (Tree.witness (-1638027 / 6250000) true))))))))

private theorem cover5LLRRRRLLLLRRLLLR : Exterior false true false (⟨(-1 / 8), (0), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (0), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (0), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (0), (1 / 4)⟩ : Box) 1 cover5LLRRRRLLLLRRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRLLLLRRLLL : Exterior false true false (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (0), (1 / 4)⟩ : Box) 0 = (⟨(-1 / 4), (-1 / 8), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (0), (1 / 4)⟩ : Box) 0 = (⟨(-1 / 8), (0), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (0), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (0), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRLLLLRRLLLL) (hr.symm ▸ cover5LLRRRRLLLLRRLLLR)

private def cover5LLRRRRLLLLRRLLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRLLLLRRLLR : Exterior false true false (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (1 / 4), (1 / 2)⟩ : Box) 0 cover5LLRRRRLLLLRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRLLLLRRLL : Exterior false true false (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (0), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (0), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (0), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRLLLLRRLLL) (hr.symm ▸ cover5LLRRRRLLLLRRLLR)

private def cover5LLRRRRLLLLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-7 / 32) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-15 / 64) true)
              (Tree.split
                (Tree.witness (-15 / 64) true)
                (Tree.split
                  (Tree.witness (-43 / 192) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (31 / 192) false)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.witness (31 / 192) false)))))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.witness (17 / 96) false)
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (6) true)
          (Tree.split
            (Tree.witness (11 / 64) false)
            (Tree.witness (-23 / 96) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (6) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (32 / 5) true)
                        (Tree.witness (11 / 64) false))
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.split
                      (Tree.witness (11 / 64) false)
                      (Tree.witness (-49 / 192) true))))
                (Tree.witness (192 / 31) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (11 / 64) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (31 / 192) false)
                      (Tree.witness (-49 / 192) true))
                    (Tree.witness (31 / 192) false)))
                (Tree.split
                  (Tree.witness (1 / 6) false)
                  (Tree.split
                    (Tree.witness (6) true)
                    (Tree.witness (15679283 / 100000000) false)))))
            (Tree.witness (-25 / 96) true))
          (Tree.split
            (Tree.witness (1 / 6) false)
            (Tree.witness (-1 / 4) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (31 / 192) false)
            (Tree.witness (-23 / 96) true))
          (Tree.witness (1 / 6) false))
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.witness (31 / 192) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (-43 / 192) true)
              (Tree.witness (31 / 192) false)))
          (Tree.witness (31 / 192) false))
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-47 / 192) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-1638027 / 6250000) true)))))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false)))))

private theorem cover5LLRRRRLLLLRRLRL : Exterior false true false (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 0 cover5LLRRRRLLLLRRLRLTree (by decide +kernel)

private def cover5LLRRRRLLLLRRLRRTree : Tree :=
  (Tree.witness (-25 / 96) true)

private theorem cover5LLRRRRLLLLRRLRR : Exterior false true false (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) 0 cover5LLRRRRLLLLRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRLLLLRRLR : Exterior false true false (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRLLLLRRLRL) (hr.symm ▸ cover5LLRRRRLLLLRRLRR)


private theorem cover5LLRRRRLLLLRRL : Exterior false true false (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRLLLLRRLL) (hr.symm ▸ cover5LLRRRRLLLLRRLR)

public theorem cover5LLRRRRLLLLRRL_checked : Exterior false true false (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := cover5LLRRRRLLLLRRL
private def cover5LLRRRRRLRLLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-3 / 16) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (-43 / 192) true)
                (Tree.witness (-50000000 / 18699419) true)))))
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (-11 / 48) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-17 / 96) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (32 / 19) false))
                  (Tree.witness (11 / 64) false)))
              (Tree.split
                (Tree.witness (32 / 19) false)
                (Tree.split
                  (Tree.witness (192 / 121) false)
                  (Tree.split
                    (Tree.witness (1 / 6) false)
                    (Tree.witness (192 / 113) false)))))
            (Tree.split
              (Tree.witness (31 / 192) false)
              (Tree.split
                (Tree.witness (1 / 6) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (64 / 39) false))
                  (Tree.witness (15679283 / 100000000) false)))))
          (Tree.witness (96 / 59) false))
        (Tree.split
          (Tree.witness (31 / 192) false)
          (Tree.witness (-5 / 24) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 29) false)
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.witness (96 / 59) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (-7 / 32) true))
                  (Tree.witness (-5 / 24) true))
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.split
                (Tree.witness (8 / 5) false)
                (Tree.witness (-50000000 / 38852541) false)))))
        (Tree.split
          (Tree.witness (-64 / 49) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-7 / 32) true)
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.split
                (Tree.witness (96 / 59) false)
                (Tree.witness (-50000000 / 38852541) false)))
            (Tree.split
              (Tree.witness (-19 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 145) false)
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (-41 / 192) true))
                  (Tree.witness (-5 / 24) true))
                (Tree.witness (-48 / 37) false))))))))

private theorem cover5LLRRRRRLRLLLRRLL : Exterior false true false (⟨(-1 / 2), (-3 / 8), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-3 / 8), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 4)⟩ : Box) 1 cover5LLRRRRRLRLLLRRLLTree (by decide +kernel)

private def cover5LLRRRRRLRLLLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-23 / 96) true))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-15 / 64) true)
            (Tree.split
              (Tree.witness (-11 / 48) true)
              (Tree.witness (-50000000 / 38852541) false)))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-23 / 96) true))
                (Tree.witness (15679283 / 100000000) false))))))
      (Tree.witness (15679283 / 100000000) false)))

private theorem cover5LLRRRRRLRLLLRRLRL : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 4)⟩ : Box) 2 cover5LLRRRRRLRLLLRRLRLTree (by decide +kernel)

private def cover5LLRRRRRLRLLLRRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-5 / 24) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (25000000 / 5300587) true)))))
        (Tree.witness (15679283 / 100000000) false)))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRLRLLLRRLRRL : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-3 / 8), (-1 / 4), (1 / 4), (3 / 8), (3 / 4), (1), (0), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 8), (-1 / 4), (-3 / 8), (-1 / 4), (1 / 4), (3 / 8), (3 / 4), (1), (0), (1 / 4)⟩ : Box) 3 cover5LLRRRRRLRLLLRRLRRLTree (by decide +kernel)

private def cover5LLRRRRRLRLLLRRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-50000000 / 38852541) false)))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-7 / 32) true))
            (Tree.witness (-13 / 64) true))
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 115) false)
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.witness (96 / 19) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (64 / 13) true)))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (96 / 59) false)))
          (Tree.witness (-64 / 49) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-48 / 37) false)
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
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (15679283 / 100000000) false)))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 49) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 73) false)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-50000000 / 38852541) false)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-48 / 37) false))
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-64 / 49) false)))))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-192 / 149) false)))
                (Tree.witness (15679283 / 100000000) false))))))))

private theorem cover5LLRRRRRLRLLLRRLRRRL : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (3 / 4), (7 / 8), (0), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 8), (-1 / 4), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (3 / 4), (7 / 8), (0), (1 / 4)⟩ : Box) 4 cover5LLRRRRRLRLLLRRLRRRLTree (by decide +kernel)

private def cover5LLRRRRRLRLLLRRLRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (15679283 / 100000000) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-64 / 49) false))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-4 / 3) false)))
      (Tree.witness (15679283 / 100000000) false)))

private theorem cover5LLRRRRRLRLLLRRLRRRR : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (7 / 8), (1), (0), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 8), (-1 / 4), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (7 / 8), (1), (0), (1 / 4)⟩ : Box) 4 cover5LLRRRRRLRLLLRRLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLLLRRLRRR : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (3 / 4), (1), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 8), (-1 / 4), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (3 / 4), (1), (0), (1 / 4)⟩ : Box) 3 = (⟨(-3 / 8), (-1 / 4), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (3 / 4), (7 / 8), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 8), (-1 / 4), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (3 / 4), (1), (0), (1 / 4)⟩ : Box) 3 = (⟨(-3 / 8), (-1 / 4), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (7 / 8), (1), (0), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 8), (-1 / 4), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (3 / 4), (1), (0), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLRLLLRRLRRRL) (hr.symm ▸ cover5LLRRRRRLRLLLRRLRRRR)


private theorem cover5LLRRRRRLRLLLRRLRR : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-3 / 8), (-1 / 4), (1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 8), (-1 / 4), (-3 / 8), (-1 / 4), (1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 4)⟩ : Box) 2 = (⟨(-3 / 8), (-1 / 4), (-3 / 8), (-1 / 4), (1 / 4), (3 / 8), (3 / 4), (1), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 8), (-1 / 4), (-3 / 8), (-1 / 4), (1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 4)⟩ : Box) 2 = (⟨(-3 / 8), (-1 / 4), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (3 / 4), (1), (0), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 8), (-1 / 4), (-3 / 8), (-1 / 4), (1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLRLLLRRLRRL) (hr.symm ▸ cover5LLRRRRRLRLLLRRLRRR)


private theorem cover5LLRRRRRLRLLLRRLR : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 4)⟩ : Box) 1 = (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 4)⟩ : Box) 1 = (⟨(-3 / 8), (-1 / 4), (-3 / 8), (-1 / 4), (1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLRLLLRRLRL) (hr.symm ▸ cover5LLRRRRRLRLLLRRLRR)


private theorem cover5LLRRRRRLRLLLRRL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 4)⟩ : Box) 0 = (⟨(-1 / 2), (-3 / 8), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 4)⟩ : Box) 0 = (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLRLLLRRLL) (hr.symm ▸ cover5LLRRRRRLRLLLRRLR)

private def cover5LLRRRRRLRLLLRRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-49 / 192) true)
    (Tree.split
      (Tree.witness (-7 / 32) true)
      (Tree.split
        (Tree.witness (32 / 19) false)
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 19) false)
            (Tree.split
              (Tree.witness (-49 / 192) true)
              (Tree.witness (192 / 115) false)))
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRLRLLLRRRL : Exterior false true false (⟨(-1 / 2), (-3 / 8), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-3 / 8), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) 1 cover5LLRRRRRLRLLLRRRLTree (by decide +kernel)

private def cover5LLRRRRRLRLLLRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.witness (-43 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-15 / 64) true)
              (Tree.witness (48 / 29) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-49 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-15 / 64) true)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.split
                          (Tree.witness (-1 / 4) true)
                          (Tree.split
                            (Tree.split
                              (Tree.witness (-64 / 49) false)
                              (Tree.witness (-1638027 / 6250000) true))
                            (Tree.witness (-47 / 192) true)))))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-1 / 4) true)))
              (Tree.split
                (Tree.witness (48 / 29) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (48 / 29) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (25000000 / 5300587) true)
                          (Tree.split
                            (Tree.witness (25000000 / 5300587) true)
                            (Tree.split
                              (Tree.witness (-192 / 145) false)
                              (Tree.witness (32 / 7) true))))
                        (Tree.witness (25000000 / 5300587) true)))
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-47 / 192) true)
                          (Tree.witness (-192 / 145) false))
                        (Tree.witness (64 / 39) false))
                      (Tree.split
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.split
                            (Tree.split
                              (Tree.witness (15679283 / 100000000) false)
                              (Tree.witness (-1 / 4) true))
                            (Tree.witness (15679283 / 100000000) false)))
                        (Tree.split
                          (Tree.witness (25000000 / 5300587) true)
                          (Tree.split
                            (Tree.witness (192 / 41) true)
                            (Tree.split
                              (Tree.witness (15679283 / 100000000) false)
                              (Tree.witness (32 / 7) true))))))
                    (Tree.witness (48 / 29) false))))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-25 / 96) true)
              (Tree.split
                (Tree.witness (-47 / 192) true)
                (Tree.split
                  (Tree.witness (8 / 5) false)
                  (Tree.witness (-23 / 96) true))))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-47 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1 / 4) true)
                        (Tree.witness (64 / 41) false))
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-23 / 96) true)))))
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRLRLLLRRRR : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) 1 cover5LLRRRRRLRLLLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLLLRRR : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 2), (-3 / 8), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) 0 = (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLRLLLRRRL) (hr.symm ▸ cover5LLRRRRRLRLLLRRRR)


private theorem cover5LLRRRRRLRLLLRR : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLRLLLRRL) (hr.symm ▸ cover5LLRRRRRLRLLLRRR)

public theorem cover5LLRRRRRLRLLLRR_checked : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 2)⟩ : Box) := cover5LLRRRRRLRLLLRR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.witness (-53 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-13 / 48) true)
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-29 / 48) true)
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
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRLLLLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (17 / 32), (35 / 64), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (17 / 32), (35 / 64), (1 / 4), (17 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRLLLLRTree : Tree :=
  (Tree.split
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
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-29 / 48) true)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (-9 / 32) true))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (-53 / 192) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRLLLLR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (17 / 32), (35 / 64), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (17 / 32), (35 / 64), (1 / 4), (17 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRLLLL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (17 / 32), (35 / 64), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (17 / 32), (35 / 64), (1 / 4), (17 / 64)⟩ : Box) 0 = (⟨(-11 / 64), (-21 / 128), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (17 / 32), (35 / 64), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (17 / 32), (35 / 64), (1 / 4), (17 / 64)⟩ : Box) 0 = (⟨(-21 / 128), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (17 / 32), (35 / 64), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (17 / 32), (35 / 64), (1 / 4), (17 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRLLLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRLLLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (17 / 32), (35 / 64), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (17 / 32), (35 / 64), (17 / 64), (9 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRLLL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (17 / 32), (35 / 64), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (17 / 32), (35 / 64), (1 / 4), (9 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (17 / 32), (35 / 64), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (17 / 32), (35 / 64), (1 / 4), (9 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (17 / 32), (35 / 64), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (17 / 32), (35 / 64), (1 / 4), (9 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRLLRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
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
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRLLRLLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-13 / 32), (-51 / 128), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-13 / 32), (-51 / 128), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRLLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRLLRLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-1638027 / 6250000) true)))))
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
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRLLRLLRLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (1 / 4), (17 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRLLRLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRLLRLLRLRTree : Tree :=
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
                  (Tree.witness (25000000 / 5300587) true))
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
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (15679283 / 100000000) false)))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-1638027 / 6250000) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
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
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (15679283 / 100000000) false)))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRLLRLLRLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRLLRLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRLLRLLRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 3 = (⟨(-11 / 64), (-21 / 128), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 3 = (⟨(-11 / 64), (-21 / 128), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRLLRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRLLRLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRLLRLLRRTree : Tree :=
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
                (Tree.split
                  (Tree.witness (-13 / 48) true)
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
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.witness (-1638027 / 6250000) true))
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
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-60607241 / 100000000) true)))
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
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.witness (-29 / 48) true)))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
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
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRLLRLLRR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRLLRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRLLRLLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-51 / 128), (-25 / 64), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-51 / 128), (-25 / 64), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 2 = (⟨(-11 / 64), (-21 / 128), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-51 / 128), (-25 / 64), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 2 = (⟨(-11 / 64), (-21 / 128), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-51 / 128), (-25 / 64), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRLLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRLLRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRLLRLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 1 = (⟨(-11 / 64), (-21 / 128), (-13 / 32), (-51 / 128), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 1 = (⟨(-11 / 64), (-21 / 128), (-51 / 128), (-25 / 64), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRLLRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRLLRLRTree : Tree :=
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
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-60607241 / 100000000) true)))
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
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-13 / 48) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-13 / 48) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-60607241 / 100000000) true))))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRLLRLR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRLLRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 0 = (⟨(-11 / 64), (-21 / 128), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 0 = (⟨(-21 / 128), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRLLRRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRLLRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (17 / 64), (9 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRLLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRLL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (17 / 32), (35 / 64), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-8 / 3) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-29 / 48) true))
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-115 / 192) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-50000000 / 18699419) true))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.witness (-55 / 192) true))
    (Tree.split
      (Tree.split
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
                      (Tree.witness (-53 / 192) true)
                      (Tree.witness (-60607241 / 100000000) true)))
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true))))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.split
                      (Tree.witness (-13 / 48) true)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-50000000 / 18699419) true))))
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.split
                          (Tree.witness (-60607241 / 100000000) true)
                          (Tree.witness (-1638027 / 6250000) true)))
                      (Tree.witness (-60607241 / 100000000) true))))))
            (Tree.witness (-115 / 192) true)))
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
          (Tree.witness (-29 / 48) true)))
      (Tree.witness (-53 / 192) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (33 / 64), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (33 / 64), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) 2 = (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) 2 = (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (33 / 64), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRRLLTree : Tree :=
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

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRRLL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (17 / 32), (35 / 64), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (17 / 32), (35 / 64), (1 / 4), (9 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRRLRLLLLTree : Tree :=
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
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (25000000 / 5300587) true))))))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (25000000 / 5300587) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRRLRLLLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRRLRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRRLRLLLRTree : Tree :=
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
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (25000000 / 5300587) true))))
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
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (25000000 / 5300587) true)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.witness (-29 / 48) true)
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

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRRLRLLLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRRLRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRRLRLLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 2 = (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 2 = (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRRLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRRLRLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRRLRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRRLRLLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRRLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRRLRLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 1 = (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 1 = (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRRLRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-13 / 48) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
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
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRRLRLR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRRLRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 0 = (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 0 = (⟨(-21 / 128), (-5 / 32), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
      (Tree.witness (-53 / 192) true)
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRRLRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (17 / 64), (9 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRRLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (17 / 32), (35 / 64), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-60607241 / 100000000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-9 / 32) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-9 / 32) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-115 / 192) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRRRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (17 / 32), (35 / 64), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (17 / 32), (35 / 64), (1 / 4), (9 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRRRRLTree : Tree :=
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
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-1638027 / 6250000) true)))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRRRRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-53 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-53 / 192) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-115 / 192) true)
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-53 / 192) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-1638027 / 6250000) true))))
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
                (Tree.witness (-55 / 192) true)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (-9 / 32) true)
                (Tree.witness (25000000 / 5300587) true)))))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-29 / 48) true)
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
            (Tree.witness (-7 / 24) true))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (-53 / 192) true)))
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRRRRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (35 / 64), (9 / 16), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (35 / 64), (9 / 16), (17 / 64), (9 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRRRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (35 / 64), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (35 / 64), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (35 / 64), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (35 / 64), (9 / 16), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (35 / 64), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (17 / 32), (35 / 64), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (35 / 64), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) 2 = (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) 2 = (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) 1 = (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) 1 = (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLRR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLR_checked : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLR
private def cover5LLRRRRRRRLRLLRRLRLLRRLTree : Tree :=
  (Tree.witness (-9 / 32) true)

private theorem cover5LLRRRRRRRLRLLRRLRLLRRL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 2 cover5LLRRRRRRRLRLLRRLRLLRRLTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLRRLRLLRRL_checked : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := cover5LLRRRRRRRLRLLRRLRLLRRL
private def cover5LLRRRRRRRLRLLRRLRLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (192 / 43) true))
        (Tree.split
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
                        (Tree.witness (48 / 11) true)
                        (Tree.witness (-1638027 / 6250000) true)))))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (64 / 15) true)))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (64 / 15) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-1638027 / 6250000) true)))))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (25 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (23 / 192) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (1 / 8) false)))))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLRRLRLLRRRL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 3 cover5LLRRRRRRRLRLLRRLRLLRRRLTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLRRLRLLRRRL_checked : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := cover5LLRRRRRRRLRLLRRLRLLRRRL
private def cover5LLRRRRRRRLRLLRRLRRRTree : Tree :=
  (Tree.split
    (Tree.witness (-192 / 143) false)
    (Tree.split
      (Tree.witness (-192 / 139) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-4 / 3) false))))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.witness (-96 / 71) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 71) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (23 / 192) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (23 / 192) false))
                    (Tree.witness (-192 / 143) false))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (23 / 192) false)
                        (Tree.split
                          (Tree.witness (-48 / 35) false)
                          (Tree.witness (1 / 8) false)))
                      (Tree.witness (1 / 8) false))
                    (Tree.witness (-192 / 143) false))))
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-48 / 35) false)))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-9 / 32) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-192 / 139) false)
                        (Tree.witness (-59 / 192) true))
                      (Tree.split
                        (Tree.witness (-48 / 35) false)
                        (Tree.witness (-1638027 / 6250000) true)))))))
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 71) false)
                (Tree.witness (23 / 192) false))
              (Tree.witness (-53 / 192) true)))
          (Tree.witness (-64 / 47) false)))))

private theorem cover5LLRRRRRRRLRLLRRLRRR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 4), (1 / 2)⟩ : Box) 4 cover5LLRRRRRRRLRLLRRLRRRTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLRRLRRR_checked : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 4), (1 / 2)⟩ : Box) := cover5LLRRRRRRRLRLLRRLRRR
private def cover5LLRRRRRRRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-65 / 192) true)
      (Tree.split
        (Tree.witness (-3 / 8) true)
        (Tree.split
          (Tree.witness (-11 / 32) true)
          (Tree.split
            (Tree.witness (-11 / 24) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-35 / 96) true)
                (Tree.split
                  (Tree.witness (-25 / 64) true)
                  (Tree.split
                    (Tree.witness (-23 / 64) true)
                    (Tree.split
                      (Tree.witness (-13 / 24) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-71 / 192) true)
                          (Tree.witness (-60607241 / 100000000) true))
                        (Tree.witness (-85 / 192) true))))))
              (Tree.witness (-83 / 192) true))))))
    (Tree.witness (-5 / 12) true))

private theorem cover5LLRRRRRRRRRLLL : Exterior false true false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 2), (1)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 2), (1)⟩ : Box) 4 cover5LLRRRRRRRRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRRRLLRLLTree : Tree :=
  (Tree.witness (-5 / 16) true)

private theorem cover5LLRRRRRRRRRLLRLL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 1 cover5LLRRRRRRRRRLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRRRLLRLRLTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRRRLLRLRL : Exterior false true false (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 2 cover5LLRRRRRRRRRLLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRRRLLRLRRLTree : Tree :=
  (Tree.witness (-5 / 16) true)

private theorem cover5LLRRRRRRRRRLLRLRRL : Exterior false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 3 cover5LLRRRRRRRRRLLRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRRRLLRLRRRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-17 / 48) true)
    (Tree.split
      (Tree.witness (-21 / 64) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1 / 3) true)
            (Tree.split
              (Tree.witness (-23 / 64) true)
              (Tree.split
                (Tree.witness (-65 / 192) true)
                (Tree.split
                  (Tree.witness (-67 / 192) true)
                  (Tree.split
                    (Tree.witness (-2 / 3) true)
                    (Tree.witness (-3 / 8) true))))))
          (Tree.witness (-25 / 64) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-61 / 192) true)
            (Tree.split
              (Tree.witness (-65 / 192) true)
              (Tree.split
                (Tree.witness (-31 / 96) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-5 / 16) true)
                      (Tree.witness (-131 / 192) true))
                    (Tree.witness (-23 / 64) true))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1 / 3) true)
                        (Tree.witness (-65 / 96) true))
                      (Tree.witness (-131 / 192) true))
                    (Tree.witness (-67 / 192) true))))))
          (Tree.witness (-3 / 8) true)))))

private theorem cover5LLRRRRRRRRRLLRLRRRLLL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) 1 cover5LLRRRRRRRRRLLRLRRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRRRLLRLRRRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (-11 / 32) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1 / 3) true)
            (Tree.split
              (Tree.witness (-17 / 48) true)
              (Tree.split
                (Tree.witness (-31 / 96) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-73 / 192) true))
                  (Tree.split
                    (Tree.witness (-11 / 16) true)
                    (Tree.witness (-35 / 96) true))))))
          (Tree.witness (-37 / 96) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-61 / 192) true)
            (Tree.split
              (Tree.witness (-1 / 3) true)
              (Tree.split
                (Tree.witness (-5 / 16) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-131 / 192) true)
                    (Tree.witness (-17 / 48) true))
                  (Tree.witness (5 / 48) false)))))
          (Tree.witness (-35 / 96) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-17 / 48) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-11 / 32) true)
                  (Tree.split
                    (Tree.witness (-65 / 96) true)
                    (Tree.witness (-71 / 192) true)))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.witness (-11 / 32) true)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-19 / 48) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1 / 3) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-43 / 64) true)
                    (Tree.witness (-23 / 64) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-5 / 16) true)
                      (Tree.witness (-133 / 192) true))
                    (Tree.witness (-67 / 192) true)))
                (Tree.split
                  (Tree.witness (-21 / 32) true)
                  (Tree.split
                    (Tree.witness (-67 / 96) true)
                    (Tree.witness (-11 / 32) true)))))
            (Tree.split
              (Tree.split
                (Tree.witness (-21 / 64) true)
                (Tree.split
                  (Tree.witness (-127 / 192) true)
                  (Tree.split
                    (Tree.witness (-67 / 96) true)
                    (Tree.witness (-23 / 64) true))))
              (Tree.split
                (Tree.split
                  (Tree.witness (-43 / 64) true)
                  (Tree.split
                    (Tree.witness (-17 / 24) true)
                    (Tree.witness (-65 / 192) true)))
                (Tree.witness (-67 / 96) true))))
          (Tree.witness (-71 / 192) true)))))

private theorem cover5LLRRRRRRRRRLLRLRRRLLR : Exterior false true false (⟨(-1 / 16), (0), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 16), (0), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) 1 cover5LLRRRRRRRRRLLRLRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRRRLLRLRRRLL : Exterior false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) 0 = (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) 0 = (⟨(-1 / 16), (0), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRRRLLRLRRRLLL) (hr.symm ▸ cover5LLRRRRRRRRRLLRLRRRLLR)

private def cover5LLRRRRRRRRRLLRLRRRLRTree : Tree :=
  (Tree.witness (-19 / 48) true)

private theorem cover5LLRRRRRRRRRLLRLRRRLR : Exterior false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (5 / 8), (3 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (5 / 8), (3 / 4)⟩ : Box) 0 cover5LLRRRRRRRRRLLRLRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRRRLLRLRRRL : Exterior false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (3 / 4)⟩ : Box) 4 = (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (3 / 4)⟩ : Box) 4 = (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (3 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRRRLLRLRRRLL) (hr.symm ▸ cover5LLRRRRRRRRRLLRLRRRLR)

private def cover5LLRRRRRRRRRLLRLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-31 / 96) true)
          (Tree.split
            (Tree.split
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
                          (Tree.witness (-2 / 3) true))
                        (Tree.witness (-11 / 32) true))
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-59 / 192) true)
                          (Tree.split
                            (Tree.witness (-31 / 96) true)
                            (Tree.witness (-133 / 192) true)))
                        (Tree.witness (-65 / 192) true))))))
              (Tree.witness (-23 / 64) true))
            (Tree.witness (-19 / 64) true))))
      (Tree.split
        (Tree.witness (-1 / 3) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-61 / 192) true)
                (Tree.witness (3 / 32) false))
              (Tree.witness (-17 / 48) true))
            (Tree.split
              (Tree.witness (3 / 32) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-31 / 96) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-5 / 16) true)
                          (Tree.witness (-11 / 16) true))
                        (Tree.witness (-11 / 32) true))
                      (Tree.split
                        (Tree.witness (19 / 192) false)
                        (Tree.witness (-65 / 192) true)))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-67 / 96) true)
                        (Tree.witness (-65 / 192) true))
                      (Tree.split
                        (Tree.witness (-133 / 192) true)
                        (Tree.witness (-1 / 3) true)))))
                (Tree.split
                  (Tree.witness (5 / 48) false)
                  (Tree.split
                    (Tree.witness (19 / 192) false)
                    (Tree.witness (-67 / 96) true))))
              (Tree.witness (-17 / 48) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-31 / 96) true)
                  (Tree.split
                    (Tree.witness (-29 / 96) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-11 / 16) true)
                        (Tree.witness (-21 / 64) true))
                      (Tree.witness (19 / 192) false))))
                (Tree.witness (17 / 192) false))
              (Tree.witness (-11 / 32) true))))))
    (Tree.witness (-3 / 8) true))

private theorem cover5LLRRRRRRRRRLLRLRRRR : Exterior false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 2), (3 / 4)⟩ : Box) 4 cover5LLRRRRRRRRRLLRLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRRRLLRLRRR : Exterior false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 3 = (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 3 = (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRRRLLRLRRRL) (hr.symm ▸ cover5LLRRRRRRRRRLLRLRRRR)


private theorem cover5LLRRRRRRRRRLLRLRR : Exterior false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 2 = (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 2 = (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRRRLLRLRRL) (hr.symm ▸ cover5LLRRRRRRRRRLLRLRRR)


private theorem cover5LLRRRRRRRRRLLRLR : Exterior false true false (⟨(-1 / 8), (0), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 1 = (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 1 = (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (0), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRRRLLRLRL) (hr.symm ▸ cover5LLRRRRRRRRRLLRLRR)


private theorem cover5LLRRRRRRRRRLLRL : Exterior false true false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 0 = (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 0 = (⟨(-1 / 8), (0), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRRRLLRLL) (hr.symm ▸ cover5LLRRRRRRRRRLLRLR)

private def cover5LLRRRRRRRRRLLRRTree : Tree :=
  (Tree.witness (-37 / 96) true)

private theorem cover5LLRRRRRRRRRLLRR : Exterior false true false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (3 / 4), (1), (3 / 4), (1)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (3 / 4), (1), (3 / 4), (1)⟩ : Box) 0 cover5LLRRRRRRRRRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRRRLLR : Exterior false true false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (1)⟩ : Box) 4 = (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (1)⟩ : Box) 4 = (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (3 / 4), (1), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (1)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRRRLLRL) (hr.symm ▸ cover5LLRRRRRRRRRLLRR)


private theorem cover5LLRRRRRRRRRLL : Exterior false true false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 3 = (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 3 = (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRRRLLL) (hr.symm ▸ cover5LLRRRRRRRRRLLR)

private def cover5LLRRRRRRRRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-35 / 96) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-43 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-23 / 64) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-3 / 8) true)
                      (Tree.split
                        (Tree.witness (-192 / 145) false)
                        (Tree.witness (-25 / 64) true)))
                    (Tree.witness (-4 / 3) false)))
                (Tree.split
                  (Tree.witness (-37 / 96) true)
                  (Tree.split
                    (Tree.witness (-11 / 32) true)
                    (Tree.split
                      (Tree.witness (-103 / 192) true)
                      (Tree.split
                        (Tree.witness (-192 / 145) false)
                        (Tree.witness (-83 / 192) true))))))
              (Tree.witness (-41 / 96) true)))
          (Tree.split
            (Tree.witness (-25 / 48) true)
            (Tree.split
              (Tree.witness (-192 / 143) false)
              (Tree.witness (-29 / 64) true)))))
      (Tree.split
        (Tree.witness (-79 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-13 / 24) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-13 / 32) true)
                  (Tree.split
                    (Tree.witness (-71 / 192) true)
                    (Tree.witness (-107 / 192) true)))
                (Tree.split
                  (Tree.witness (-41 / 96) true)
                  (Tree.witness (-9 / 16) true)))
              (Tree.witness (-91 / 192) true)))
          (Tree.witness (-13 / 24) true))))
    (Tree.witness (-29 / 64) true))

private theorem cover5LLRRRRRRRRRLRL : Exterior false true false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (3 / 4), (1), (1 / 2), (3 / 4), (1 / 2), (1)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (3 / 4), (1), (1 / 2), (3 / 4), (1 / 2), (1)⟩ : Box) 4 cover5LLRRRRRRRRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRRRLRRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-32 / 11) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 47) false)
            (Tree.split
              (Tree.witness (-1 / 3) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-48 / 35) false)
                    (Tree.witness (-37 / 96) true))
                  (Tree.split
                    (Tree.witness (-96 / 71) false)
                    (Tree.witness (-35 / 96) true)))
                (Tree.witness (-64 / 47) false))))
          (Tree.witness (-37 / 96) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 71) false)
            (Tree.split
              (Tree.witness (-31 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-96 / 71) false)
                    (Tree.witness (-67 / 192) true))
                  (Tree.witness (-192 / 137) false))
                (Tree.witness (-96 / 71) false))))
          (Tree.witness (-23 / 64) true)))
      (Tree.witness (-192 / 61) true)))

private theorem cover5LLRRRRRRRRRLRRLL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-1 / 4), (3 / 4), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-1 / 4), (3 / 4), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 1 cover5LLRRRRRRRRRLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRRRLRRLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-1 / 3) true)
    (Tree.witness (-192 / 67) true))

private theorem cover5LLRRRRRRRRRLRRLRL : Exterior false true false (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (3 / 4), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (3 / 4), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 2 cover5LLRRRRRRRRRLRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRRRLRRLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-61 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-17 / 48) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-65 / 192) true)
                      (Tree.split
                        (Tree.witness (-125 / 192) true)
                        (Tree.witness (-71 / 192) true)))
                    (Tree.witness (-121 / 192) true)))
                (Tree.split
                  (Tree.witness (-67 / 192) true)
                  (Tree.witness (-21 / 32) true)))
              (Tree.witness (-19 / 48) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-21 / 64) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-64 / 47) false)
                        (Tree.witness (-23 / 64) true))
                      (Tree.witness (-32 / 23) false))
                    (Tree.witness (-64 / 47) false)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1 / 3) true)
                    (Tree.split
                      (Tree.witness (-21 / 64) true)
                      (Tree.witness (-32 / 23) false)))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-23 / 64) true))
                      (Tree.split
                        (Tree.witness (-11 / 16) true)
                        (Tree.witness (-11 / 32) true)))
                    (Tree.witness (-131 / 192) true))))
              (Tree.witness (-3 / 8) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 139) false)
              (Tree.witness (-13 / 32) true))
            (Tree.split
              (Tree.witness (-64 / 47) false)
              (Tree.witness (-71 / 192) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-31 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-43 / 96) true))
            (Tree.witness (-3) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-79 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-5 / 16) true)
                    (Tree.witness (-131 / 192) true))
                  (Tree.witness (-133 / 192) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-71 / 192) true)))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-71 / 192) true)
                (Tree.witness (-60607241 / 100000000) true)))))))
    (Tree.witness (-79 / 192) true))

private theorem cover5LLRRRRRRRRRLRRLRRLL : Exterior false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (3 / 4), (7 / 8), (3 / 4), (7 / 8), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (3 / 4), (7 / 8), (3 / 4), (7 / 8), (1 / 2), (3 / 4)⟩ : Box) 4 cover5LLRRRRRRRRRLRRLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRRRLRRLRRLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-64 / 21) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 139) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-31 / 96) true)
                (Tree.witness (-192 / 139) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-11 / 16) true)
                    (Tree.witness (-65 / 192) true))
                  (Tree.split
                    (Tree.witness (-65 / 96) true)
                    (Tree.witness (-1 / 3) true)))
                (Tree.witness (-32 / 23) false))))
          (Tree.witness (-23 / 64) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 139) false)
            (Tree.split
              (Tree.witness (-59 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-32 / 23) false)
                    (Tree.witness (-21 / 64) true))
                  (Tree.split
                    (Tree.witness (-32 / 23) false)
                    (Tree.witness (-21 / 64) true)))
                (Tree.witness (-192 / 139) false))))
          (Tree.witness (-67 / 192) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 47) false)
          (Tree.witness (-11 / 32) true))
        (Tree.witness (-192 / 137) false))))

private theorem cover5LLRRRRRRRRRLRRLRRLRLL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-1 / 4), (3 / 4), (7 / 8), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-1 / 4), (3 / 4), (7 / 8), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 1 cover5LLRRRRRRRRRLRRLRRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRRRLRRLRRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-5 / 16) true)
      (Tree.witness (-3) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-5 / 16) true)
                (Tree.split
                  (Tree.witness (-65 / 96) true)
                  (Tree.split
                    (Tree.witness (-17 / 24) true)
                    (Tree.witness (-11 / 32) true))))
              (Tree.witness (-131 / 192) true))
            (Tree.witness (-131 / 192) true))
          (Tree.witness (-11 / 32) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-5 / 16) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-17 / 24) true)
                    (Tree.witness (-65 / 192) true))
                  (Tree.split
                    (Tree.witness (-45 / 64) true)
                    (Tree.witness (-1 / 3) true))))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-137 / 192) true)
                    (Tree.witness (-61 / 192) true))
                  (Tree.witness (7 / 64) false))
                (Tree.witness (-17 / 24) true)))
            (Tree.witness (19 / 192) false))
          (Tree.witness (-1 / 3) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-67 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-35 / 96) true)
              (Tree.split
                (Tree.witness (-11 / 32) true)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.witness (-17 / 48) true)
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.split
          (Tree.witness (-133 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-67 / 192) true)
              (Tree.split
                (Tree.witness (-1 / 3) true)
                (Tree.witness (-11 / 16) true)))
            (Tree.split
              (Tree.witness (-65 / 192) true)
              (Tree.witness (-45 / 64) true)))))))

private theorem cover5LLRRRRRRRRRLRRLRRLRLR : Exterior false true false (⟨(-1 / 16), (0), (-3 / 8), (-1 / 4), (3 / 4), (7 / 8), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 16), (0), (-3 / 8), (-1 / 4), (3 / 4), (7 / 8), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 1 cover5LLRRRRRRRRRLRRLRRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRRRLRRLRRLRL : Exterior false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (3 / 4), (7 / 8), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (3 / 4), (7 / 8), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 0 = (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-1 / 4), (3 / 4), (7 / 8), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (3 / 4), (7 / 8), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 0 = (⟨(-1 / 16), (0), (-3 / 8), (-1 / 4), (3 / 4), (7 / 8), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (3 / 4), (7 / 8), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRRRLRRLRRLRLL) (hr.symm ▸ cover5LLRRRRRRRRRLRRLRRLRLR)

private def cover5LLRRRRRRRRRLRRLRRLRRTree : Tree :=
  (Tree.witness (-73 / 192) true)

private theorem cover5LLRRRRRRRRRLRRLRRLRR : Exterior false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (3 / 4), (7 / 8), (7 / 8), (1), (5 / 8), (3 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (3 / 4), (7 / 8), (7 / 8), (1), (5 / 8), (3 / 4)⟩ : Box) 0 cover5LLRRRRRRRRRLRRLRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRRRLRRLRRLR : Exterior false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (3 / 4), (7 / 8), (7 / 8), (1), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (3 / 4), (7 / 8), (7 / 8), (1), (1 / 2), (3 / 4)⟩ : Box) 4 = (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (3 / 4), (7 / 8), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (3 / 4), (7 / 8), (7 / 8), (1), (1 / 2), (3 / 4)⟩ : Box) 4 = (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (3 / 4), (7 / 8), (7 / 8), (1), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (3 / 4), (7 / 8), (7 / 8), (1), (1 / 2), (3 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRRRLRRLRRLRL) (hr.symm ▸ cover5LLRRRRRRRRRLRRLRRLRR)


private theorem cover5LLRRRRRRRRRLRRLRRL : Exterior false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (3 / 4), (7 / 8), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (3 / 4), (7 / 8), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 3 = (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (3 / 4), (7 / 8), (3 / 4), (7 / 8), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (3 / 4), (7 / 8), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 3 = (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (3 / 4), (7 / 8), (7 / 8), (1), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (3 / 4), (7 / 8), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRRRLRRLRRLL) (hr.symm ▸ cover5LLRRRRRRRRRLRRLRRLR)

private def cover5LLRRRRRRRRRLRRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-48 / 35) false)
        (Tree.split
          (Tree.witness (-32 / 11) true)
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.witness (-83 / 192) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-64 / 47) false)
        (Tree.split
          (Tree.witness (-32 / 11) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-192 / 139) false)
                  (Tree.witness (-137 / 192) true))))
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.split
        (Tree.witness (-71 / 192) true)
        (Tree.split
          (Tree.witness (-77 / 192) true)
          (Tree.split
            (Tree.witness (-73 / 192) true)
            (Tree.split
              (Tree.witness (-5 / 12) true)
              (Tree.split
                (Tree.witness (-24 / 17) false)
                (Tree.witness (-7 / 16) true))))))))

private theorem cover5LLRRRRRRRRRLRRLRRR : Exterior false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (7 / 8), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (7 / 8), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 3 cover5LLRRRRRRRRRLRRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRRRLRRLRR : Exterior false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (3 / 4), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (3 / 4), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 2 = (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (3 / 4), (7 / 8), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (3 / 4), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 2 = (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (7 / 8), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (3 / 4), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRRRLRRLRRL) (hr.symm ▸ cover5LLRRRRRRRRRLRRLRRR)


private theorem cover5LLRRRRRRRRRLRRLR : Exterior false true false (⟨(-1 / 8), (0), (-1 / 2), (-1 / 4), (3 / 4), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 2), (-1 / 4), (3 / 4), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 1 = (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (3 / 4), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 2), (-1 / 4), (3 / 4), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 1 = (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (3 / 4), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (0), (-1 / 2), (-1 / 4), (3 / 4), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRRRLRRLRL) (hr.symm ▸ cover5LLRRRRRRRRRLRRLRR)


private theorem cover5LLRRRRRRRRRLRRL : Exterior false true false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (3 / 4), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (3 / 4), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 0 = (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-1 / 4), (3 / 4), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (3 / 4), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 0 = (⟨(-1 / 8), (0), (-1 / 2), (-1 / 4), (3 / 4), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (3 / 4), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRRRLRRLL) (hr.symm ▸ cover5LLRRRRRRRRRLRRLR)

private def cover5LLRRRRRRRRRLRRRTree : Tree :=
  (Tree.witness (-13 / 32) true)

private theorem cover5LLRRRRRRRRRLRRR : Exterior false true false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (3 / 4), (1), (3 / 4), (1), (3 / 4), (1)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (3 / 4), (1), (3 / 4), (1), (3 / 4), (1)⟩ : Box) 0 cover5LLRRRRRRRRRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRRRLRR : Exterior false true false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (3 / 4), (1), (3 / 4), (1), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (3 / 4), (1), (3 / 4), (1), (1 / 2), (1)⟩ : Box) 4 = (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (3 / 4), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (3 / 4), (1), (3 / 4), (1), (1 / 2), (1)⟩ : Box) 4 = (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (3 / 4), (1), (3 / 4), (1), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (3 / 4), (1), (3 / 4), (1), (1 / 2), (1)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRRRLRRL) (hr.symm ▸ cover5LLRRRRRRRRRLRRR)


private theorem cover5LLRRRRRRRRRLR : Exterior false true false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (3 / 4), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (3 / 4), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 3 = (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (3 / 4), (1), (1 / 2), (3 / 4), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (3 / 4), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 3 = (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (3 / 4), (1), (3 / 4), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (3 / 4), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRRRLRL) (hr.symm ▸ cover5LLRRRRRRRRRLRR)


private theorem cover5LLRRRRRRRRRL : Exterior false true false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 2 = (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 2 = (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (3 / 4), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRRRLL) (hr.symm ▸ cover5LLRRRRRRRRRLR)

public theorem cover5LLRRRRRRRRRL_checked : Exterior false true false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := cover5LLRRRRRRRRRL

end CFM.Six.PhaseCover
