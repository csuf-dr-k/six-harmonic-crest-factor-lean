module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover4LLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-67 / 192) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-41 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-11 / 32) true)
                      (Tree.witness (-15 / 16) false))
                    (Tree.witness (-185 / 192) false))
                  (Tree.witness (-35 / 96) true))
                (Tree.witness (-25 / 64) true)))
            (Tree.split
              (Tree.witness (-11 / 24) true)
              (Tree.split
                (Tree.witness (-91 / 96) false)
                (Tree.split
                  (Tree.witness (-61 / 64) false)
                  (Tree.witness (-15 / 32) true)))))
          (Tree.witness (-11 / 24) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-85 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-32) true)
                    (Tree.witness (-11 / 24) true))
                  (Tree.witness (-192 / 5) true))
                (Tree.split
                  (Tree.witness (-83 / 192) true)
                  (Tree.split
                    (Tree.witness (-32) true)
                    (Tree.witness (-47 / 96) true)))))
            (Tree.split
              (Tree.witness (-23 / 48) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-11 / 24) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-96) true)
                      (Tree.witness (-49 / 96) true))
                    (Tree.witness (-101 / 192) true)))
                (Tree.witness (-95 / 192) true))))
          (Tree.witness (-95 / 192) true)))
      (Tree.witness (-83 / 192) true)))

private theorem cover4LLRL : Exterior false true true (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0), (-1), (1)⟩ : Box) :=
  check_sound false true true (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0), (-1), (1)⟩ : Box) 4 cover4LLRLTree (by decide +kernel)

private def cover4LLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-29 / 96) true)
            (Tree.split
              (Tree.witness (96 / 61) false)
              (Tree.witness (-3 / 8) true)))
          (Tree.witness (48 / 31) false))
        (Tree.split
          (Tree.witness (-35 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 21) true)
              (Tree.witness (-67 / 192) true))
            (Tree.witness (-71 / 192) true))))
      (Tree.split
        (Tree.witness (64 / 39) false)
        (Tree.split
          (Tree.split
            (Tree.witness (12 / 7) false)
            (Tree.witness (-85 / 192) true))
          (Tree.witness (48 / 31) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-23 / 64) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (96 / 65) false)
              (Tree.witness (-73 / 192) true))))
        (Tree.witness (-73 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (16 / 9) false)
              (Tree.split
                (Tree.witness (-25 / 64) true)
                (Tree.witness (192 / 109) false)))
            (Tree.witness (-25 / 64) true))
          (Tree.witness (32 / 21) false))
        (Tree.split
          (Tree.witness (-7 / 16) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-37 / 96) true)
                (Tree.witness (96 / 59) false))
              (Tree.witness (-3 / 8) true))
            (Tree.witness (-85 / 192) true))))))

private theorem cover4LLRRL : Exterior false true true (⟨(-1), (0), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false true true (⟨(-1), (0), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 cover4LLRRLTree (by decide +kernel)

private def cover4LLRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-7 / 16) true)
                (Tree.witness (-29 / 32) false))
              (Tree.witness (17 / 48) false))
            (Tree.split
              (Tree.witness (-15 / 16) false)
              (Tree.witness (32 / 23) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-11 / 24) true)
              (Tree.witness (192 / 121) false))
            (Tree.witness (-15 / 32) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (71 / 192) false)
            (Tree.witness (-91 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-31 / 64) true)
              (Tree.witness (17 / 48) false))
            (Tree.witness (-95 / 192) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1) false)
              (Tree.witness (19 / 64) false))
            (Tree.witness (-1) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-23 / 24) false)
                  (Tree.split
                    (Tree.witness (-191 / 192) false)
                    (Tree.witness (-49 / 96) true)))
                (Tree.witness (-1) false))
              (Tree.split
                (Tree.witness (192 / 133) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (13 / 48) false)
                      (Tree.witness (-1) false))
                    (Tree.witness (96 / 65) false))
                  (Tree.split
                    (Tree.witness (9 / 32) false)
                    (Tree.split
                      (Tree.witness (13 / 48) false)
                      (Tree.witness (-1) false))))))
            (Tree.witness (-1) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-191 / 192) false)
                  (Tree.witness (-95 / 192) true))
                (Tree.witness (-1) false))
              (Tree.witness (13 / 48) false))
            (Tree.witness (-1) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-49 / 96) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1) false)
                    (Tree.witness (-25 / 48) true))
                  (Tree.witness (-101 / 192) true)))
              (Tree.witness (7 / 24) false))
            (Tree.witness (-103 / 192) true)))))
    (Tree.split
      (Tree.witness (192 / 139) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25 / 96) false)
            (Tree.witness (192 / 151) false))
          (Tree.witness (64 / 47) false))
        (Tree.witness (7 / 24) false))))

private theorem cover4LLRRRLLL : Exterior false true true (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false true true (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) 3 cover4LLRRRLLLTree (by decide +kernel)

private def cover4LLRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-47 / 96) true)
      (Tree.witness (-1) false))
    (Tree.split
      (Tree.witness (192 / 157) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (6 / 5) false)
            (Tree.witness (-1) false))
          (Tree.witness (64 / 53) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1) false)
              (Tree.witness (53 / 192) false))
            (Tree.witness (-64 / 63) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-53 / 96) true)
              (Tree.witness (192 / 151) false))
            (Tree.witness (-109 / 192) true))))))

private theorem cover4LLRRRLLR : Exterior false true true (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false true true (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) 3 cover4LLRRRLLRTree (by decide +kernel)


private theorem cover4LLRRRLL : Exterior false true true (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover4LLRRRLLL) (hr.symm ▸ cover4LLRRRLLR)

private def cover4LLRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 131) false)
          (Tree.witness (-89 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-49 / 96) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-1) false)
                          (Tree.witness (32 / 19) false))
                        (Tree.witness (-1) false))
                      (Tree.witness (16 / 11) false))
                    (Tree.witness (-49 / 96) true)))
                (Tree.witness (32 / 21) false))
              (Tree.witness (-13 / 24) true))
            (Tree.witness (192 / 143) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 24) true)
                (Tree.split
                  (Tree.witness (-49 / 96) true)
                  (Tree.split
                    (Tree.witness (24 / 17) false)
                    (Tree.witness (-53 / 96) true))))
              (Tree.witness (-9 / 16) true))
            (Tree.witness (-53 / 96) true))))
      (Tree.witness (192 / 139) false))
    (Tree.split
      (Tree.witness (-101 / 192) true)
      (Tree.witness (16 / 13) false)))

private theorem cover4LLRRRLR : Exterior false true true (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false true true (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 cover4LLRRRLRTree (by decide +kernel)


private theorem cover4LLRRRL : Exterior false true true (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover4LLRRRLL) (hr.symm ▸ cover4LLRRRLR)

private def cover4LLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-89 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (9 / 32) false)
                (Tree.witness (-35 / 64) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-35 / 64) true)
                  (Tree.witness (49 / 192) false))
                (Tree.witness (-109 / 192) true)))
            (Tree.witness (-35 / 64) true)))
        (Tree.witness (31 / 96) false))
      (Tree.split
        (Tree.witness (-17 / 32) true)
        (Tree.split
          (Tree.witness (-47 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.witness (19 / 64) false)
              (Tree.witness (-109 / 192) true))
            (Tree.witness (-37 / 64) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-97 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 67) false)
            (Tree.witness (-23 / 48) true))
          (Tree.split
            (Tree.split
              (Tree.witness (7 / 24) false)
              (Tree.witness (48 / 35) false))
            (Tree.witness (-107 / 192) true))))
      (Tree.witness (-17 / 32) true)))

private theorem cover4LLRRRR : Exterior false true true (⟨(-1 / 2), (0), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false true true (⟨(-1 / 2), (0), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 cover4LLRRRRTree (by decide +kernel)


private theorem cover4LLRRR : Exterior false true true (⟨(-1), (0), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(-1 / 2), (0), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1), (0), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover4LLRRRL) (hr.symm ▸ cover4LLRRRR)


private theorem cover4LLRR : Exterior false true true (⟨(-1), (0), (-1), (0), (0), (1), (0), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (0), (1), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (0), (1), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1), (0), (-1), (0), (0), (1), (0), (1), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover4LLRRL) (hr.symm ▸ cover4LLRRR)


private theorem cover4LLR : Exterior false true true (⟨(-1), (0), (-1), (0), (0), (1), (-1), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (0), (1), (-1), (1), (-1), (1)⟩ : Box) 3 = (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0), (-1), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (0), (1), (-1), (1), (-1), (1)⟩ : Box) 3 = (⟨(-1), (0), (-1), (0), (0), (1), (0), (1), (-1), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1), (0), (-1), (0), (0), (1), (-1), (1), (-1), (1)⟩ : Box) 3 (hl.symm ▸ cover4LLRL) (hr.symm ▸ cover4LLRR)

public theorem cover4LLR_checked : Exterior false true true (⟨(-1), (0), (-1), (0), (0), (1), (-1), (1), (-1), (1)⟩ : Box) := cover4LLR
private def cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 37) true)
          (Tree.split
            (Tree.witness (96 / 19) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 37) true)
                    (Tree.split
                      (Tree.witness (96 / 19) true)
                      (Tree.split
                        (Tree.witness (-113 / 192) true)
                        (Tree.witness (96 / 19) true))))
                  (Tree.witness (192 / 37) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (96 / 19) true)
                    (Tree.split
                      (Tree.witness (-113 / 192) true)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.split
                          (Tree.witness (96 / 19) true)
                          (Tree.witness (-19 / 32) true)))))
                  (Tree.witness (96 / 19) true)))
              (Tree.witness (96 / 19) true))))
        (Tree.witness (192 / 37) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 37) true)
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 19) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (192 / 37) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-19 / 32) true)
              (Tree.witness (96 / 19) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-113 / 192) true)
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (96 / 19) true)))
                    (Tree.witness (-29 / 48) true))
                  (Tree.witness (-115 / 192) true))
                (Tree.witness (-29 / 48) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-53 / 192) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-13 / 48) true)
                          (Tree.witness (-113 / 192) true))
                        (Tree.witness (-1638027 / 6250000) true))))
                  (Tree.witness (96 / 19) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-13 / 48) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-115 / 192) true)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.split
                        (Tree.witness (-115 / 192) true)
                        (Tree.witness (-1638027 / 6250000) true))))
                  (Tree.witness (96 / 19) true))))))
        (Tree.witness (96 / 19) true)))
    (Tree.witness (64 / 13) true))

private theorem cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (7 / 16), (15 / 32), (3 / 16), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (7 / 16), (15 / 32), (3 / 16), (1 / 4)⟩ : Box) 4 cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLLLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLLRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (96 / 19) true)
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (96 / 19) true)
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (192 / 37) true)))
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
      (Tree.witness (31 / 192) false)
      (Tree.witness (64 / 13) true)))

private theorem cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLLRLLLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-27 / 64), (7 / 16), (29 / 64), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-27 / 64), (7 / 16), (29 / 64), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) 3 cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLLRLLLLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLLRLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (96 / 19) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 37) true)
                (Tree.witness (96 / 19) true))
              (Tree.witness (31 / 192) false))
            (Tree.witness (96 / 19) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 25) true)
              (Tree.witness (-19 / 32) true))
            (Tree.split
              (Tree.witness (-96 / 37) true)
              (Tree.split
                (Tree.witness (-64 / 25) true)
                (Tree.witness (96 / 19) true))))
          (Tree.split
            (Tree.witness (-64 / 25) true)
            (Tree.split
              (Tree.witness (-64 / 25) true)
              (Tree.split
                (Tree.witness (-64 / 25) true)
                (Tree.split
                  (Tree.witness (96 / 19) true)
                  (Tree.witness (-64 / 25) true)))))))
      (Tree.split
        (Tree.witness (192 / 37) true)
        (Tree.split
          (Tree.witness (96 / 19) true)
          (Tree.split
            (Tree.witness (-19 / 32) true)
            (Tree.witness (96 / 19) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (31 / 192) false)
                (Tree.witness (-113 / 192) true))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (96 / 19) true))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (31 / 192) false)
                (Tree.witness (96 / 19) true))
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.split
          (Tree.split
            (Tree.witness (-29 / 48) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 37) true)
                (Tree.witness (96 / 19) true))
              (Tree.witness (-113 / 192) true)))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 25) true)
                (Tree.split
                  (Tree.witness (64 / 13) true)
                  (Tree.witness (-19 / 32) true)))
              (Tree.witness (31 / 192) false)))))
      (Tree.split
        (Tree.witness (96 / 19) true)
        (Tree.witness (-113 / 192) true))))

private theorem cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLLRLLLRLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-27 / 64), (29 / 64), (15 / 32), (15 / 32), (31 / 64), (3 / 16), (13 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-27 / 64), (29 / 64), (15 / 32), (15 / 32), (31 / 64), (3 / 16), (13 / 64)⟩ : Box) 0 cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLLRLLLRLLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLLRLLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-17 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (64 / 13) true)
                    (Tree.split
                      (Tree.witness (-113 / 192) true)
                      (Tree.witness (-1638027 / 6250000) true))))))
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.witness (96 / 19) true)))

private theorem cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLLRLLLRLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-27 / 64), (29 / 64), (15 / 32), (15 / 32), (31 / 64), (13 / 64), (7 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-27 / 64), (29 / 64), (15 / 32), (15 / 32), (31 / 64), (13 / 64), (7 / 32)⟩ : Box) 0 cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLLRLLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLLRLLLRL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-27 / 64), (29 / 64), (15 / 32), (15 / 32), (31 / 64), (3 / 16), (7 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-27 / 64), (29 / 64), (15 / 32), (15 / 32), (31 / 64), (3 / 16), (7 / 32)⟩ : Box) 4 = (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-27 / 64), (29 / 64), (15 / 32), (15 / 32), (31 / 64), (3 / 16), (13 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-27 / 64), (29 / 64), (15 / 32), (15 / 32), (31 / 64), (3 / 16), (7 / 32)⟩ : Box) 4 = (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-27 / 64), (29 / 64), (15 / 32), (15 / 32), (31 / 64), (13 / 64), (7 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-27 / 64), (29 / 64), (15 / 32), (15 / 32), (31 / 64), (3 / 16), (7 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLLRLLLRLL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLLRLLLRLR)

private def cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLLRLLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 37) true)
                (Tree.witness (96 / 19) true))
              (Tree.witness (31 / 192) false)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-96 / 37) true))
      (Tree.split
        (Tree.split
          (Tree.witness (96 / 19) true)
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (31 / 192) false)
                  (Tree.witness (-29 / 48) true))
                (Tree.witness (-115 / 192) true))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.witness (96 / 19) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 19) true)
                  (Tree.split
                    (Tree.witness (96 / 19) true)
                    (Tree.witness (-96 / 37) true)))
                (Tree.witness (96 / 19) true))))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (31 / 192) false)
                  (Tree.witness (-64 / 25) true))
                (Tree.witness (64 / 13) true))
              (Tree.witness (15679283 / 100000000) false))))))
    (Tree.witness (31 / 192) false))

private theorem cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLLRLLLRRL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-27 / 64), (29 / 64), (15 / 32), (31 / 64), (1 / 2), (3 / 16), (13 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-27 / 64), (29 / 64), (15 / 32), (31 / 64), (1 / 2), (3 / 16), (13 / 64)⟩ : Box) 0 cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLLRLLLRRLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLLRLLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-96 / 37) true)
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.split
        (Tree.witness (96 / 19) true)
        (Tree.split
          (Tree.witness (96 / 19) true)
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 13) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 19) true)
                  (Tree.split
                    (Tree.witness (64 / 13) true)
                    (Tree.witness (-96 / 37) true)))
                (Tree.witness (96 / 19) true)))
            (Tree.witness (-1638027 / 6250000) true)))))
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
                  (Tree.witness (-96 / 37) true)))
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
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.split
        (Tree.witness (64 / 13) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 13) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (64 / 13) true)
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.witness (96 / 19) true)))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.witness (31 / 192) false)
            (Tree.witness (-1638027 / 6250000) true))))))

private theorem cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLLRLLLRRR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-27 / 64), (29 / 64), (15 / 32), (31 / 64), (1 / 2), (13 / 64), (7 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-27 / 64), (29 / 64), (15 / 32), (31 / 64), (1 / 2), (13 / 64), (7 / 32)⟩ : Box) 0 cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLLRLLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLLRLLLRR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-27 / 64), (29 / 64), (15 / 32), (31 / 64), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-27 / 64), (29 / 64), (15 / 32), (31 / 64), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) 4 = (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-27 / 64), (29 / 64), (15 / 32), (31 / 64), (1 / 2), (3 / 16), (13 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-27 / 64), (29 / 64), (15 / 32), (31 / 64), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) 4 = (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-27 / 64), (29 / 64), (15 / 32), (31 / 64), (1 / 2), (13 / 64), (7 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-27 / 64), (29 / 64), (15 / 32), (31 / 64), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLLRLLLRRL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLLRLLLRRR)


private theorem cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLLRLLLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-27 / 64), (29 / 64), (15 / 32), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-27 / 64), (29 / 64), (15 / 32), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) 3 = (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-27 / 64), (29 / 64), (15 / 32), (15 / 32), (31 / 64), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-27 / 64), (29 / 64), (15 / 32), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) 3 = (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-27 / 64), (29 / 64), (15 / 32), (31 / 64), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-27 / 64), (29 / 64), (15 / 32), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLLRLLLRL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLLRLLLRR)


private theorem cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLLRLLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-27 / 64), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-27 / 64), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) 2 = (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-27 / 64), (7 / 16), (29 / 64), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-27 / 64), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) 2 = (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-27 / 64), (29 / 64), (15 / 32), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-27 / 64), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLLRLLLL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLLRLLLR)

private def cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLLRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (192 / 37) true)
    (Tree.split
      (Tree.witness (96 / 19) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 19) true)
              (Tree.split
                (Tree.witness (96 / 19) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (96 / 19) true))))
            (Tree.witness (192 / 37) true))
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-115 / 192) true))
            (Tree.witness (-115 / 192) true)))
        (Tree.witness (96 / 19) true))))

private theorem cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLLRLLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) 2 cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLLRLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) 1 = (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-27 / 64), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) 1 = (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLLRLLL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLLRLLR)

private def cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.witness (96 / 19) true)
          (Tree.witness (15679283 / 100000000) false)))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-19 / 32) true))
            (Tree.witness (-113 / 192) true))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (64 / 13) true))
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-19 / 32) true)))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.witness (31 / 192) false)
                        (Tree.split
                          (Tree.witness (-19 / 32) true)
                          (Tree.witness (15679283 / 100000000) false))))
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.split
              (Tree.witness (96 / 19) true)
              (Tree.split
                (Tree.witness (96 / 19) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (64 / 13) true)
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (96 / 19) true)))))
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
              (Tree.witness (64 / 13) true)
              (Tree.split
                (Tree.witness (-7 / 12) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (64 / 13) true)
                    (Tree.witness (15679283 / 100000000) false))))))))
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
                    (Tree.witness (-17 / 64) true)
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.witness (15679283 / 100000000) false))))
          (Tree.witness (15679283 / 100000000) false)))))

private theorem cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLLRLRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-7 / 16), (-27 / 64), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-7 / 16), (-27 / 64), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) 2 cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLLRLRLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192 / 37) true)
      (Tree.witness (15679283 / 100000000) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (96 / 19) true))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 19) true)
              (Tree.split
                (Tree.witness (96 / 19) true)
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.witness (15679283 / 100000000) false)))))

private theorem cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLLRLRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-27 / 64), (-13 / 32), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-27 / 64), (-13 / 32), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) 2 cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLLRLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) 1 = (⟨(-11 / 64), (-5 / 32), (-7 / 16), (-27 / 64), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) 1 = (⟨(-11 / 64), (-5 / 32), (-27 / 64), (-13 / 32), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLLRLRL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLLRLRR)


private theorem cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLLRL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) 0 = (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) 0 = (⟨(-11 / 64), (-5 / 32), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLLRLL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLLRLR)

private def cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.witness (64 / 13) true)))

private theorem cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLLRR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (7 / 32), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (7 / 32), (1 / 4)⟩ : Box) 0 cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLLR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLLRL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLLRR)


private theorem cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 3 = (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (7 / 16), (15 / 32), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 3 = (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLLL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLLR)

private def cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-19 / 32) true)
              (Tree.split
                (Tree.witness (96 / 19) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-55 / 192) true)
                    (Tree.witness (-113 / 192) true))
                  (Tree.witness (-7 / 12) true))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 25) true)
                  (Tree.witness (-115 / 192) true))
                (Tree.witness (-115 / 192) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-13 / 48) true)
                    (Tree.witness (-48 / 19) true))
                  (Tree.witness (96 / 19) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-53 / 192) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-96 / 37) true)
                          (Tree.witness (-113 / 192) true))
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.witness (-64 / 25) true))
                  (Tree.split
                    (Tree.witness (96 / 19) true)
                    (Tree.witness (-19 / 32) true))))))
          (Tree.split
            (Tree.witness (-113 / 192) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-64 / 25) true)
                (Tree.witness (-19 / 32) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (-37 / 64) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (96 / 19) true)))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-113 / 192) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-37 / 64) true)
                      (Tree.split
                        (Tree.witness (-115 / 192) true)
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.witness (-19 / 32) true))
                  (Tree.witness (-19 / 32) true))
                (Tree.witness (-19 / 32) true))))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-7 / 24) true)
        (Tree.witness (64 / 13) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-59 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-55 / 192) true)
                (Tree.witness (-113 / 192) true))
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.witness (96 / 19) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-115 / 192) true)
              (Tree.witness (-59 / 192) true)))))))

private theorem cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLRL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (7 / 16), (15 / 32), (3 / 16), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (7 / 16), (15 / 32), (3 / 16), (1 / 4)⟩ : Box) 4 cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLRLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLRRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-64 / 25) true)
        (Tree.witness (-113 / 192) true))
      (Tree.witness (-19 / 32) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-64 / 25) true)
        (Tree.split
          (Tree.witness (64 / 13) true)
          (Tree.witness (-96 / 37) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 25) true)
                (Tree.split
                  (Tree.witness (-17 / 64) true)
                  (Tree.witness (-19 / 32) true)))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-96 / 37) true)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-64 / 25) true))
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 13) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (96 / 19) true)
                    (Tree.witness (-115 / 192) true))
                  (Tree.witness (-115 / 192) true))
                (Tree.witness (-115 / 192) true))
              (Tree.witness (64 / 13) true)))
          (Tree.split
            (Tree.witness (-113 / 192) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 25) true)
                  (Tree.witness (-19 / 32) true))
                (Tree.witness (-19 / 32) true))))))))

private theorem cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLRRLLLLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-27 / 64), (15 / 32), (31 / 64), (15 / 32), (31 / 64), (3 / 16), (7 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-27 / 64), (15 / 32), (31 / 64), (15 / 32), (31 / 64), (3 / 16), (7 / 32)⟩ : Box) 4 cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLRRLLLLLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLRRLLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-48 / 19) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-96 / 37) true)
              (Tree.witness (-115 / 192) true)))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-64 / 25) true)
              (Tree.split
                (Tree.witness (-64 / 25) true)
                (Tree.witness (-29 / 48) true)))))
        (Tree.witness (-29 / 48) true)))
    (Tree.split
      (Tree.witness (-64 / 25) true)
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLRRLLLLRL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-27 / 64), (15 / 32), (31 / 64), (31 / 64), (1 / 2), (3 / 16), (13 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-27 / 64), (15 / 32), (31 / 64), (31 / 64), (1 / 2), (3 / 16), (13 / 64)⟩ : Box) 0 cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLRRLLLLRLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLRRLLLLRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-64 / 25) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 25) true)
              (Tree.witness (96 / 19) true))
            (Tree.split
              (Tree.witness (-96 / 37) true)
              (Tree.witness (64 / 13) true)))
          (Tree.witness (64 / 13) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 37) true)
            (Tree.split
              (Tree.witness (-64 / 25) true)
              (Tree.split
                (Tree.witness (64 / 13) true)
                (Tree.witness (-96 / 37) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (96 / 19) true))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (64 / 13) true)))))
      (Tree.witness (-64 / 25) true)))

private theorem cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLRRLLLLRRL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-7 / 16), (-27 / 64), (15 / 32), (31 / 64), (31 / 64), (1 / 2), (13 / 64), (7 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-7 / 16), (-27 / 64), (15 / 32), (31 / 64), (31 / 64), (1 / 2), (13 / 64), (7 / 32)⟩ : Box) 1 cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLRRLLLLRRLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLRRLLLLRRRTree : Tree :=
  (Tree.split
    (Tree.witness (-96 / 37) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 13) true)
                  (Tree.witness (-96 / 37) true))
                (Tree.witness (-19 / 32) true))
              (Tree.witness (-113 / 192) true))
            (Tree.witness (-19 / 32) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (96 / 19) true))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (64 / 13) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 37) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 13) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-115 / 192) true)))
            (Tree.witness (31 / 192) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (64 / 13) true)
                (Tree.split
                  (Tree.witness (64 / 13) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-96 / 37) true)
                      (Tree.split
                        (Tree.witness (-96 / 37) true)
                        (Tree.witness (-19 / 32) true)))
                    (Tree.witness (-1638027 / 6250000) true)))))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (64 / 13) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-115 / 192) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-19 / 32) true)
                    (Tree.witness (-1638027 / 6250000) true))))))))
      (Tree.split
        (Tree.split
          (Tree.witness (-29 / 48) true)
          (Tree.split
            (Tree.witness (-96 / 37) true)
            (Tree.split
              (Tree.witness (-64 / 25) true)
              (Tree.witness (-115 / 192) true))))
        (Tree.split
          (Tree.witness (-115 / 192) true)
          (Tree.split
            (Tree.witness (-96 / 37) true)
            (Tree.split
              (Tree.witness (-64 / 25) true)
              (Tree.witness (-19 / 32) true)))))))

private theorem cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLRRLLLLRRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-7 / 16), (-27 / 64), (15 / 32), (31 / 64), (31 / 64), (1 / 2), (13 / 64), (7 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-7 / 16), (-27 / 64), (15 / 32), (31 / 64), (31 / 64), (1 / 2), (13 / 64), (7 / 32)⟩ : Box) 1 cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLRRLLLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLRRLLLLRR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-27 / 64), (15 / 32), (31 / 64), (31 / 64), (1 / 2), (13 / 64), (7 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-27 / 64), (15 / 32), (31 / 64), (31 / 64), (1 / 2), (13 / 64), (7 / 32)⟩ : Box) 0 = (⟨(-3 / 16), (-23 / 128), (-7 / 16), (-27 / 64), (15 / 32), (31 / 64), (31 / 64), (1 / 2), (13 / 64), (7 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-27 / 64), (15 / 32), (31 / 64), (31 / 64), (1 / 2), (13 / 64), (7 / 32)⟩ : Box) 0 = (⟨(-23 / 128), (-11 / 64), (-7 / 16), (-27 / 64), (15 / 32), (31 / 64), (31 / 64), (1 / 2), (13 / 64), (7 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-27 / 64), (15 / 32), (31 / 64), (31 / 64), (1 / 2), (13 / 64), (7 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLRRLLLLRRL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLRRLLLLRRR)


private theorem cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLRRLLLLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-27 / 64), (15 / 32), (31 / 64), (31 / 64), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-27 / 64), (15 / 32), (31 / 64), (31 / 64), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) 4 = (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-27 / 64), (15 / 32), (31 / 64), (31 / 64), (1 / 2), (3 / 16), (13 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-27 / 64), (15 / 32), (31 / 64), (31 / 64), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) 4 = (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-27 / 64), (15 / 32), (31 / 64), (31 / 64), (1 / 2), (13 / 64), (7 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-27 / 64), (15 / 32), (31 / 64), (31 / 64), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLRRLLLLRL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLRRLLLLRR)


private theorem cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLRRLLLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-27 / 64), (15 / 32), (31 / 64), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-27 / 64), (15 / 32), (31 / 64), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) 3 = (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-27 / 64), (15 / 32), (31 / 64), (15 / 32), (31 / 64), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-27 / 64), (15 / 32), (31 / 64), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) 3 = (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-27 / 64), (15 / 32), (31 / 64), (31 / 64), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-27 / 64), (15 / 32), (31 / 64), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLRRLLLLL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLRRLLLLR)

private def cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLRRLLLRTree : Tree :=
  (Tree.witness (-64 / 25) true)

private theorem cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLRRLLLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-27 / 64), (31 / 64), (1 / 2), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-27 / 64), (31 / 64), (1 / 2), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) 3 cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLRRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLRRLLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-27 / 64), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-27 / 64), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) 2 = (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-27 / 64), (15 / 32), (31 / 64), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-27 / 64), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) 2 = (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-27 / 64), (31 / 64), (1 / 2), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-27 / 64), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLRRLLLL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLRRLLLR)

private def cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (96 / 19) true)
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 19) true)
              (Tree.witness (-115 / 192) true))
            (Tree.witness (-115 / 192) true))))
      (Tree.split
        (Tree.witness (-115 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 13) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-115 / 192) true)
                  (Tree.witness (96 / 19) true))
                (Tree.split
                  (Tree.witness (-19 / 32) true)
                  (Tree.split
                    (Tree.witness (64 / 13) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (64 / 13) true)
                        (Tree.witness (-96 / 37) true))
                      (Tree.witness (64 / 13) true))))))
            (Tree.witness (96 / 19) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 13) true)
                (Tree.split
                  (Tree.witness (-19 / 32) true)
                  (Tree.witness (64 / 13) true)))
              (Tree.split
                (Tree.witness (-115 / 192) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (64 / 13) true)
                        (Tree.witness (-29 / 48) true))
                      (Tree.witness (-115 / 192) true))
                    (Tree.witness (-29 / 48) true)))))
            (Tree.split
              (Tree.witness (96 / 19) true)
              (Tree.witness (-60607241 / 100000000) true))))))
    (Tree.witness (-113 / 192) true))

private theorem cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLRRLLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) 2 cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLRRLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) 1 = (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-27 / 64), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) 1 = (⟨(-3 / 16), (-11 / 64), (-27 / 64), (-13 / 32), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLRRLLL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLRRLLR)

private def cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-19 / 32) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-113 / 192) true)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-96 / 37) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-113 / 192) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-19 / 32) true))
                    (Tree.witness (-19 / 32) true))))
              (Tree.witness (-29 / 48) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-19 / 32) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-29 / 48) true))))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (31 / 192) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-64 / 25) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-17 / 64) true)
                      (Tree.split
                        (Tree.witness (64 / 13) true)
                        (Tree.witness (-115 / 192) true)))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (-115 / 192) true))
                      (Tree.witness (-115 / 192) true))))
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
                        (Tree.witness (-113 / 192) true)))
                    (Tree.witness (15679283 / 100000000) false))))
              (Tree.witness (-19 / 32) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-115 / 192) true))
            (Tree.witness (-19 / 32) true)))))
    (Tree.witness (-115 / 192) true))

private theorem cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLRRLRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-7 / 16), (-27 / 64), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-7 / 16), (-27 / 64), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) 2 cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLRRLRLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-115 / 192) true)
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-115 / 192) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (31 / 192) false)
                        (Tree.witness (-29 / 48) true))
                      (Tree.witness (-29 / 48) true))
                    (Tree.witness (15679283 / 100000000) false))))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLRRLRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-27 / 64), (-13 / 32), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-27 / 64), (-13 / 32), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) 2 cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLRRLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) 1 = (⟨(-11 / 64), (-5 / 32), (-7 / 16), (-27 / 64), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) 1 = (⟨(-11 / 64), (-5 / 32), (-27 / 64), (-13 / 32), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLRRLRL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLRRLRR)


private theorem cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLRRL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) 0 = (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) 0 = (⟨(-11 / 64), (-5 / 32), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLRRLL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLRRLR)

private def cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-53 / 192) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-50000000 / 18699419) true))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (-96 / 37) true)
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 13) true)
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (64 / 13) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (64 / 13) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.split
                            (Tree.witness (-17 / 64) true)
                            (Tree.split
                              (Tree.witness (-115 / 192) true)
                              (Tree.witness (-1638027 / 6250000) true))))
                        (Tree.witness (64 / 13) true)))
                    (Tree.witness (25000000 / 5300587) true))))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 19) true)
                (Tree.witness (-96 / 37) true))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 13) true)
                (Tree.witness (-19 / 32) true))
              (Tree.witness (-113 / 192) true)))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 13) true)
                  (Tree.split
                    (Tree.witness (-96 / 37) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (64 / 13) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (64 / 13) true)))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-19 / 32) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-96 / 37) true)
                        (Tree.witness (-115 / 192) true))
                      (Tree.witness (-115 / 192) true))
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-192 / 73) true))
              (Tree.split
                (Tree.witness (64 / 13) true)
                (Tree.witness (-29 / 48) true))))
          (Tree.witness (-9 / 32) true)))))

private theorem cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLRRRL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (7 / 32), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (7 / 32), (1 / 4)⟩ : Box) 1 cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLRRRLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-9 / 32) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-19 / 32) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-115 / 192) true))
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-1638027 / 6250000) true))))))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-53 / 192) true)
              (Tree.witness (-115 / 192) true)))
          (Tree.split
            (Tree.witness (-9 / 32) true)
            (Tree.witness (-115 / 192) true)))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-19 / 32) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-96 / 37) true)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-64 / 25) true)))
          (Tree.split
            (Tree.witness (-96 / 37) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-19 / 32) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLRRRRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-7 / 16), (-27 / 64), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (7 / 32), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-7 / 16), (-27 / 64), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (7 / 32), (1 / 4)⟩ : Box) 2 cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLRRRRLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 13) true)
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 19) true)
              (Tree.witness (-19 / 32) true))
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 13) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-19 / 32) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-17 / 64) true)
                        (Tree.witness (-115 / 192) true))
                      (Tree.witness (-115 / 192) true))
                    (Tree.witness (-115 / 192) true))
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.witness (64 / 13) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 13) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-115 / 192) true))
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
              (Tree.witness (-29 / 48) true))))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-19 / 32) true)
        (Tree.witness (-7 / 24) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-7 / 12) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-53 / 192) true)))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-29 / 48) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.split
          (Tree.witness (-53 / 192) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.witness (-19 / 32) true)))))))

private theorem cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLRRRRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-27 / 64), (-13 / 32), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (7 / 32), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-27 / 64), (-13 / 32), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (7 / 32), (1 / 4)⟩ : Box) 2 cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLRRRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (7 / 32), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (7 / 32), (1 / 4)⟩ : Box) 1 = (⟨(-11 / 64), (-5 / 32), (-7 / 16), (-27 / 64), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (7 / 32), (1 / 4)⟩ : Box) 1 = (⟨(-11 / 64), (-5 / 32), (-27 / 64), (-13 / 32), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (7 / 32), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLRRRRL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLRRRRR)


private theorem cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLRRR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (7 / 32), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (7 / 32), (1 / 4)⟩ : Box) 0 = (⟨(-3 / 16), (-11 / 64), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (7 / 32), (1 / 4)⟩ : Box) 0 = (⟨(-11 / 64), (-5 / 32), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (7 / 32), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLRRRL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLRRRR)


private theorem cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLRR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLRRL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLRRR)


private theorem cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 3 = (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (7 / 16), (15 / 32), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 3 = (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLRL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLRR)


private theorem cover5LLRRRRRLLLRLRRLLLRRRRRRRRLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 2 = (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 2 = (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRRRRRLLR)

private def cover5LLRRRRRLLLRLRRLLLRRRRRRRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (96 / 19) true)
    (Tree.split
      (Tree.split
        (Tree.witness (-29 / 48) true)
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-19 / 32) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.split
          (Tree.witness (64 / 13) true)
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (64 / 13) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.witness (25000000 / 5300587) true))))))

private theorem cover5LLRRRRRLLLRLRRLLLRRRRRRRRLR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 2 cover5LLRRRRRLLLRLRRLLLRRRRRRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLRLRRLLLRRRRRRRRL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 1 = (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 1 = (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRRRRRLL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRRRRRLR)

public theorem cover5LLRRRRRLLLRLRRLLLRRRRRRRRL_checked : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) := cover5LLRRRRRLLLRLRRLLLRRRRRRRRL
private def cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (13 / 96) false)
        (Tree.witness (-21 / 32) true))
      (Tree.witness (-127 / 192) true))
    (Tree.witness (-2 / 3) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (5 / 16), (11 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (13 / 96) false)
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.witness (13 / 96) false)))
              (Tree.witness (13 / 96) false))
            (Tree.split
              (Tree.split
                (Tree.witness (9 / 64) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-53 / 192) true)
                    (Tree.split
                      (Tree.witness (192 / 43) true)
                      (Tree.split
                        (Tree.witness (48 / 11) true)
                        (Tree.split
                          (Tree.witness (9 / 64) false)
                          (Tree.witness (-53 / 192) true)))))
                  (Tree.split
                    (Tree.witness (9 / 64) false)
                    (Tree.split
                      (Tree.witness (13 / 96) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-31 / 48) true)
                          (Tree.witness (48 / 11) true))
                        (Tree.witness (13 / 96) false))))))
              (Tree.witness (9 / 64) false)))
          (Tree.split
            (Tree.witness (48 / 11) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-31 / 48) true)
                (Tree.witness (48 / 11) true))
              (Tree.split
                (Tree.witness (13 / 96) false)
                (Tree.split
                  (Tree.witness (48 / 11) true)
                  (Tree.witness (13 / 96) false))))))
        (Tree.witness (13 / 96) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (48 / 11) true))
        (Tree.split
          (Tree.witness (-53 / 192) true)
          (Tree.split
            (Tree.witness (192 / 43) true)
            (Tree.split
              (Tree.witness (48 / 11) true)
              (Tree.split
                (Tree.witness (13 / 96) false)
                (Tree.witness (-9 / 32) true)))))))
    (Tree.split
      (Tree.witness (13 / 96) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-53 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (48 / 11) true)
                  (Tree.witness (13 / 96) false))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (13 / 96) false)
                (Tree.witness (-1638027 / 6250000) true)))))
        (Tree.witness (13 / 96) false))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (9 / 16), (37 / 64), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (9 / 16), (37 / 64), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-41 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-4 / 3) false)
                    (Tree.split
                      (Tree.witness (-53 / 192) true)
                      (Tree.witness (-31 / 48) true)))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (9 / 64) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-4 / 3) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-41 / 64) true)
                  (Tree.witness (48 / 11) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-4 / 3) false)
                    (Tree.witness (-31 / 48) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-53 / 192) true)
                      (Tree.witness (48 / 11) true))
                    (Tree.split
                      (Tree.witness (-53 / 192) true)
                      (Tree.witness (48 / 11) true)))))
              (Tree.split
                (Tree.split
                  (Tree.witness (-125 / 192) true)
                  (Tree.split
                    (Tree.witness (-4 / 3) false)
                    (Tree.witness (-31 / 48) true)))
                (Tree.witness (-4 / 3) false))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-31 / 48) true)
                  (Tree.witness (-53 / 192) true))
                (Tree.witness (13 / 96) false))
              (Tree.split
                (Tree.witness (-41 / 64) true)
                (Tree.split
                  (Tree.witness (-125 / 192) true)
                  (Tree.witness (-13 / 48) true))))
            (Tree.split
              (Tree.split
                (Tree.witness (-41 / 64) true)
                (Tree.witness (9 / 64) false))
              (Tree.witness (-125 / 192) true)))))
      (Tree.split
        (Tree.witness (13 / 96) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-13 / 48) true)
              (Tree.witness (-4 / 3) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (13 / 96) false)
                  (Tree.split
                    (Tree.witness (-13 / 48) true)
                    (Tree.witness (9 / 64) false)))
                (Tree.witness (13 / 96) false))
              (Tree.witness (-4 / 3) false)))
          (Tree.witness (13 / 96) false))))
    (Tree.witness (-4 / 3) false))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLRLLLL : Exterior false true false (⟨(-5 / 32), (-19 / 128), (-5 / 16), (-39 / 128), (37 / 64), (19 / 32), (23 / 32), (47 / 64), (11 / 32), (23 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-19 / 128), (-5 / 16), (-39 / 128), (37 / 64), (19 / 32), (23 / 32), (47 / 64), (11 / 32), (23 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-127 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 11) true)
              (Tree.witness (-125 / 192) true))
            (Tree.witness (-125 / 192) true))
          (Tree.witness (-125 / 192) true)))
      (Tree.split
        (Tree.witness (-21 / 32) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-125 / 192) true)
                  (Tree.witness (48 / 11) true))
                (Tree.witness (9 / 64) false))
              (Tree.witness (-41 / 64) true))
            (Tree.witness (-31 / 48) true))
          (Tree.witness (-31 / 48) true))))
    (Tree.witness (-21 / 32) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLRLLLR : Exterior false true false (⟨(-5 / 32), (-19 / 128), (-39 / 128), (-19 / 64), (37 / 64), (19 / 32), (23 / 32), (47 / 64), (11 / 32), (23 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-19 / 128), (-39 / 128), (-19 / 64), (37 / 64), (19 / 32), (23 / 32), (47 / 64), (11 / 32), (23 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLRLLL : Exterior false true false (⟨(-5 / 32), (-19 / 128), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (23 / 32), (47 / 64), (11 / 32), (23 / 64)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-19 / 128), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (23 / 32), (47 / 64), (11 / 32), (23 / 64)⟩ : Box) 1 = (⟨(-5 / 32), (-19 / 128), (-5 / 16), (-39 / 128), (37 / 64), (19 / 32), (23 / 32), (47 / 64), (11 / 32), (23 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-19 / 128), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (23 / 32), (47 / 64), (11 / 32), (23 / 64)⟩ : Box) 1 = (⟨(-5 / 32), (-19 / 128), (-39 / 128), (-19 / 64), (37 / 64), (19 / 32), (23 / 32), (47 / 64), (11 / 32), (23 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-19 / 128), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (23 / 32), (47 / 64), (11 / 32), (23 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLRLLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (9 / 64) false)
      (Tree.witness (-21 / 32) true))
    (Tree.witness (-21 / 32) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLRLLR : Exterior false true false (⟨(-19 / 128), (-9 / 64), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (23 / 32), (47 / 64), (11 / 32), (23 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-19 / 128), (-9 / 64), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (23 / 32), (47 / 64), (11 / 32), (23 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLRLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (23 / 32), (47 / 64), (11 / 32), (23 / 64)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (23 / 32), (47 / 64), (11 / 32), (23 / 64)⟩ : Box) 0 = (⟨(-5 / 32), (-19 / 128), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (23 / 32), (47 / 64), (11 / 32), (23 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (23 / 32), (47 / 64), (11 / 32), (23 / 64)⟩ : Box) 0 = (⟨(-19 / 128), (-9 / 64), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (23 / 32), (47 / 64), (11 / 32), (23 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (23 / 32), (47 / 64), (11 / 32), (23 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLRLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-53 / 192) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-9 / 32) true)
                      (Tree.witness (-31 / 48) true))
                    (Tree.witness (-31 / 48) true))
                  (Tree.witness (-55 / 192) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-53 / 192) true)
                    (Tree.witness (-41 / 64) true))
                  (Tree.witness (-1638027 / 6250000) true))))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.witness (-53 / 192) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-53 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-4 / 3) false)
                  (Tree.witness (-9 / 32) true))
                (Tree.split
                  (Tree.witness (-4 / 3) false)
                  (Tree.witness (-9 / 32) true)))
              (Tree.witness (-4 / 3) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.witness (-192 / 143) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-125 / 192) true)
                  (Tree.witness (-9 / 32) true))
                (Tree.split
                  (Tree.witness (-31 / 48) true)
                  (Tree.witness (-9 / 32) true)))
              (Tree.witness (-31 / 48) true))))
        (Tree.witness (-55 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 143) false)
          (Tree.split
            (Tree.witness (-53 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-31 / 48) true)
                  (Tree.witness (-9 / 32) true))
                (Tree.split
                  (Tree.witness (-41 / 64) true)
                  (Tree.witness (-9 / 32) true)))
              (Tree.witness (-4 / 3) false))))
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLRLRLL : Exterior false true false (⟨(-5 / 32), (-19 / 128), (-5 / 16), (-39 / 128), (37 / 64), (19 / 32), (23 / 32), (47 / 64), (23 / 64), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-19 / 128), (-5 / 16), (-39 / 128), (37 / 64), (19 / 32), (23 / 32), (47 / 64), (23 / 64), (3 / 8)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLRLRLRLTree : Tree :=
  (Tree.split
    (Tree.witness (48 / 11) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (48 / 11) true)
            (Tree.split
              (Tree.witness (48 / 11) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 143) false)
                  (Tree.split
                    (Tree.witness (-13 / 48) true)
                    (Tree.witness (48 / 11) true)))
                (Tree.witness (-9 / 32) true))))
          (Tree.witness (48 / 11) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 11) true)
              (Tree.split
                (Tree.witness (13 / 96) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-31 / 48) true)
                (Tree.witness (-53 / 192) true))
              (Tree.split
                (Tree.witness (-41 / 64) true)
                (Tree.witness (-53 / 192) true))))
          (Tree.witness (48 / 11) true)))
      (Tree.witness (-53 / 192) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLRLRLRL : Exterior false true false (⟨(-5 / 32), (-19 / 128), (-39 / 128), (-19 / 64), (37 / 64), (75 / 128), (23 / 32), (47 / 64), (23 / 64), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-19 / 128), (-39 / 128), (-19 / 64), (37 / 64), (75 / 128), (23 / 32), (47 / 64), (23 / 64), (3 / 8)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLRLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLRLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 11) true)
              (Tree.split
                (Tree.witness (-31 / 48) true)
                (Tree.witness (48 / 11) true)))
            (Tree.witness (-41 / 64) true))
          (Tree.witness (-41 / 64) true))
        (Tree.witness (-31 / 48) true))
      (Tree.split
        (Tree.witness (48 / 11) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-9 / 32) true)
            (Tree.split
              (Tree.witness (48 / 11) true)
              (Tree.witness (-53 / 192) true)))
          (Tree.witness (48 / 11) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-41 / 64) true)
                (Tree.split
                  (Tree.witness (-4 / 3) false)
                  (Tree.split
                    (Tree.witness (-9 / 32) true)
                    (Tree.witness (48 / 11) true))))
              (Tree.witness (-192 / 143) false))
            (Tree.witness (-192 / 145) false))
          (Tree.split
            (Tree.witness (48 / 11) true)
            (Tree.witness (-125 / 192) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-41 / 64) true)
              (Tree.split
                (Tree.witness (-21 / 32) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-9 / 32) true)
                    (Tree.witness (-31 / 48) true))
                  (Tree.witness (-31 / 48) true))))
            (Tree.witness (-125 / 192) true))
          (Tree.witness (-125 / 192) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-9 / 32) true)
          (Tree.witness (48 / 11) true))
        (Tree.split
          (Tree.witness (-53 / 192) true)
          (Tree.split
            (Tree.witness (48 / 11) true)
            (Tree.split
              (Tree.witness (48 / 11) true)
              (Tree.split
                (Tree.witness (-125 / 192) true)
                (Tree.witness (-9 / 32) true))))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLRLRLRR : Exterior false true false (⟨(-5 / 32), (-19 / 128), (-39 / 128), (-19 / 64), (75 / 128), (19 / 32), (23 / 32), (47 / 64), (23 / 64), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-19 / 128), (-39 / 128), (-19 / 64), (75 / 128), (19 / 32), (23 / 32), (47 / 64), (23 / 64), (3 / 8)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLRLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLRLRLR : Exterior false true false (⟨(-5 / 32), (-19 / 128), (-39 / 128), (-19 / 64), (37 / 64), (19 / 32), (23 / 32), (47 / 64), (23 / 64), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-19 / 128), (-39 / 128), (-19 / 64), (37 / 64), (19 / 32), (23 / 32), (47 / 64), (23 / 64), (3 / 8)⟩ : Box) 2 = (⟨(-5 / 32), (-19 / 128), (-39 / 128), (-19 / 64), (37 / 64), (75 / 128), (23 / 32), (47 / 64), (23 / 64), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-19 / 128), (-39 / 128), (-19 / 64), (37 / 64), (19 / 32), (23 / 32), (47 / 64), (23 / 64), (3 / 8)⟩ : Box) 2 = (⟨(-5 / 32), (-19 / 128), (-39 / 128), (-19 / 64), (75 / 128), (19 / 32), (23 / 32), (47 / 64), (23 / 64), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-19 / 128), (-39 / 128), (-19 / 64), (37 / 64), (19 / 32), (23 / 32), (47 / 64), (23 / 64), (3 / 8)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLRLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLRLRL : Exterior false true false (⟨(-5 / 32), (-19 / 128), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (23 / 32), (47 / 64), (23 / 64), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-19 / 128), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (23 / 32), (47 / 64), (23 / 64), (3 / 8)⟩ : Box) 1 = (⟨(-5 / 32), (-19 / 128), (-5 / 16), (-39 / 128), (37 / 64), (19 / 32), (23 / 32), (47 / 64), (23 / 64), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-19 / 128), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (23 / 32), (47 / 64), (23 / 64), (3 / 8)⟩ : Box) 1 = (⟨(-5 / 32), (-19 / 128), (-39 / 128), (-19 / 64), (37 / 64), (19 / 32), (23 / 32), (47 / 64), (23 / 64), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-19 / 128), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (23 / 32), (47 / 64), (23 / 64), (3 / 8)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLRLRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-9 / 32) true)
            (Tree.split
              (Tree.witness (-53 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-125 / 192) true)
                  (Tree.witness (-9 / 32) true))
                (Tree.split
                  (Tree.witness (-125 / 192) true)
                  (Tree.witness (-9 / 32) true)))))
          (Tree.split
            (Tree.witness (-9 / 32) true)
            (Tree.split
              (Tree.witness (13 / 96) false)
              (Tree.witness (-125 / 192) true))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-53 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-31 / 48) true)
                  (Tree.witness (-9 / 32) true))
                (Tree.witness (-13 / 48) true))))
          (Tree.witness (25 / 192) false))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-53 / 192) true)
              (Tree.witness (-31 / 48) true))
            (Tree.witness (-31 / 48) true))
          (Tree.witness (-125 / 192) true))
        (Tree.witness (-9 / 32) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.split
                (Tree.witness (-31 / 48) true)
                (Tree.witness (-53 / 192) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-31 / 48) true)
                (Tree.witness (9 / 64) false))
              (Tree.witness (-125 / 192) true)))
          (Tree.witness (-31 / 48) true))
        (Tree.witness (-9 / 32) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLRLRRL : Exterior false true false (⟨(-19 / 128), (-9 / 64), (-5 / 16), (-39 / 128), (37 / 64), (19 / 32), (23 / 32), (47 / 64), (23 / 64), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-19 / 128), (-9 / 64), (-5 / 16), (-39 / 128), (37 / 64), (19 / 32), (23 / 32), (47 / 64), (23 / 64), (3 / 8)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 11) true)
              (Tree.witness (-31 / 48) true))
            (Tree.witness (-125 / 192) true))
          (Tree.witness (-125 / 192) true))
        (Tree.witness (48 / 11) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (9 / 64) false)
              (Tree.split
                (Tree.witness (-31 / 48) true)
                (Tree.witness (13 / 96) false)))
            (Tree.split
              (Tree.witness (48 / 11) true)
              (Tree.witness (-21 / 32) true)))
          (Tree.witness (-31 / 48) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-55 / 192) true)
            (Tree.witness (48 / 11) true))
          (Tree.split
            (Tree.witness (-9 / 32) true)
            (Tree.witness (48 / 11) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-21 / 32) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-53 / 192) true)
              (Tree.split
                (Tree.witness (-31 / 48) true)
                (Tree.split
                  (Tree.witness (-21 / 32) true)
                  (Tree.witness (-55 / 192) true))))
            (Tree.witness (48 / 11) true))
          (Tree.witness (-41 / 64) true)))
      (Tree.split
        (Tree.witness (-125 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-125 / 192) true)
                  (Tree.witness (-55 / 192) true))
                (Tree.split
                  (Tree.witness (-125 / 192) true)
                  (Tree.witness (-55 / 192) true))))
            (Tree.split
              (Tree.witness (48 / 11) true)
              (Tree.witness (-125 / 192) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-53 / 192) true)
              (Tree.witness (-125 / 192) true))
            (Tree.witness (-125 / 192) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLRLRRR : Exterior false true false (⟨(-19 / 128), (-9 / 64), (-39 / 128), (-19 / 64), (37 / 64), (19 / 32), (23 / 32), (47 / 64), (23 / 64), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-19 / 128), (-9 / 64), (-39 / 128), (-19 / 64), (37 / 64), (19 / 32), (23 / 32), (47 / 64), (23 / 64), (3 / 8)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLRLRR : Exterior false true false (⟨(-19 / 128), (-9 / 64), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (23 / 32), (47 / 64), (23 / 64), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-19 / 128), (-9 / 64), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (23 / 32), (47 / 64), (23 / 64), (3 / 8)⟩ : Box) 1 = (⟨(-19 / 128), (-9 / 64), (-5 / 16), (-39 / 128), (37 / 64), (19 / 32), (23 / 32), (47 / 64), (23 / 64), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-19 / 128), (-9 / 64), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (23 / 32), (47 / 64), (23 / 64), (3 / 8)⟩ : Box) 1 = (⟨(-19 / 128), (-9 / 64), (-39 / 128), (-19 / 64), (37 / 64), (19 / 32), (23 / 32), (47 / 64), (23 / 64), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-19 / 128), (-9 / 64), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (23 / 32), (47 / 64), (23 / 64), (3 / 8)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLRLR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (23 / 32), (47 / 64), (23 / 64), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (23 / 32), (47 / 64), (23 / 64), (3 / 8)⟩ : Box) 0 = (⟨(-5 / 32), (-19 / 128), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (23 / 32), (47 / 64), (23 / 64), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (23 / 32), (47 / 64), (23 / 64), (3 / 8)⟩ : Box) 0 = (⟨(-19 / 128), (-9 / 64), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (23 / 32), (47 / 64), (23 / 64), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (23 / 32), (47 / 64), (23 / 64), (3 / 8)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLRL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (23 / 32), (47 / 64), (11 / 32), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (23 / 32), (47 / 64), (11 / 32), (3 / 8)⟩ : Box) 4 = (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (23 / 32), (47 / 64), (11 / 32), (23 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (23 / 32), (47 / 64), (11 / 32), (3 / 8)⟩ : Box) 4 = (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (23 / 32), (47 / 64), (23 / 64), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (23 / 32), (47 / 64), (11 / 32), (3 / 8)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (13 / 96) false)
        (Tree.witness (-4 / 3) false))
      (Tree.split
        (Tree.witness (9 / 64) false)
        (Tree.witness (-31 / 48) true)))
    (Tree.witness (25 / 192) false))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLRRL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (47 / 64), (3 / 4), (11 / 32), (23 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (47 / 64), (3 / 4), (11 / 32), (23 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLRRRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-53 / 192) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-4 / 3) false)
          (Tree.split
            (Tree.witness (-9 / 32) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (13 / 96) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-53 / 192) true))
              (Tree.witness (-4 / 3) false))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-13 / 48) true)
          (Tree.witness (13 / 96) false))
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLRRRLL : Exterior false true false (⟨(-5 / 32), (-19 / 128), (-5 / 16), (-39 / 128), (37 / 64), (19 / 32), (47 / 64), (3 / 4), (23 / 64), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-19 / 128), (-5 / 16), (-39 / 128), (37 / 64), (19 / 32), (47 / 64), (3 / 4), (23 / 64), (3 / 8)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLRRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-53 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-4 / 3) false)
                  (Tree.witness (9 / 64) false))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (9 / 64) false)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.witness (48 / 11) true)
            (Tree.split
              (Tree.witness (48 / 11) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-4 / 3) false)
                  (Tree.witness (13 / 96) false))
                (Tree.witness (48 / 11) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (13 / 96) false)
            (Tree.split
              (Tree.split
                (Tree.witness (13 / 96) false)
                (Tree.witness (-53 / 192) true))
              (Tree.witness (13 / 96) false)))
          (Tree.split
            (Tree.witness (9 / 64) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-125 / 192) true)
                (Tree.witness (48 / 11) true))
              (Tree.witness (13 / 96) false)))))
      (Tree.witness (-53 / 192) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-13 / 48) true)
          (Tree.split
            (Tree.witness (13 / 96) false)
            (Tree.split
              (Tree.split
                (Tree.witness (13 / 96) false)
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.witness (13 / 96) false)))
              (Tree.witness (13 / 96) false))))
        (Tree.witness (13 / 96) false))
      (Tree.witness (-9 / 32) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLRRRLRL : Exterior false true false (⟨(-5 / 32), (-19 / 128), (-39 / 128), (-19 / 64), (37 / 64), (75 / 128), (47 / 64), (3 / 4), (23 / 64), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-19 / 128), (-39 / 128), (-19 / 64), (37 / 64), (75 / 128), (47 / 64), (3 / 4), (23 / 64), (3 / 8)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLRRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLRRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 143) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-125 / 192) true)
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.witness (-31 / 48) true)))
              (Tree.witness (9 / 64) false))
            (Tree.witness (-31 / 48) true))
          (Tree.witness (-31 / 48) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-9 / 32) true)
          (Tree.split
            (Tree.witness (-53 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-4 / 3) false)
                (Tree.witness (-9 / 32) true))
              (Tree.witness (-192 / 143) false))))
        (Tree.split
          (Tree.witness (-9 / 32) true)
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 11) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.split
                    (Tree.witness (-9 / 32) true)
                    (Tree.witness (-31 / 48) true)))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-31 / 48) true)
                (Tree.witness (-9 / 32) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 143) false)
                  (Tree.witness (-125 / 192) true))
                (Tree.witness (-9 / 32) true)))))))
    (Tree.split
      (Tree.split
        (Tree.witness (-4 / 3) false)
        (Tree.witness (9 / 64) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-53 / 192) true)
            (Tree.witness (-192 / 143) false)))
        (Tree.split
          (Tree.witness (-9 / 32) true)
          (Tree.split
            (Tree.witness (-53 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 143) false)
                (Tree.witness (-9 / 32) true))
              (Tree.split
                (Tree.witness (-192 / 143) false)
                (Tree.witness (-9 / 32) true))))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLRRRLRR : Exterior false true false (⟨(-5 / 32), (-19 / 128), (-39 / 128), (-19 / 64), (75 / 128), (19 / 32), (47 / 64), (3 / 4), (23 / 64), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-19 / 128), (-39 / 128), (-19 / 64), (75 / 128), (19 / 32), (47 / 64), (3 / 4), (23 / 64), (3 / 8)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLRRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLRRRLR : Exterior false true false (⟨(-5 / 32), (-19 / 128), (-39 / 128), (-19 / 64), (37 / 64), (19 / 32), (47 / 64), (3 / 4), (23 / 64), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-19 / 128), (-39 / 128), (-19 / 64), (37 / 64), (19 / 32), (47 / 64), (3 / 4), (23 / 64), (3 / 8)⟩ : Box) 2 = (⟨(-5 / 32), (-19 / 128), (-39 / 128), (-19 / 64), (37 / 64), (75 / 128), (47 / 64), (3 / 4), (23 / 64), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-19 / 128), (-39 / 128), (-19 / 64), (37 / 64), (19 / 32), (47 / 64), (3 / 4), (23 / 64), (3 / 8)⟩ : Box) 2 = (⟨(-5 / 32), (-19 / 128), (-39 / 128), (-19 / 64), (75 / 128), (19 / 32), (47 / 64), (3 / 4), (23 / 64), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-19 / 128), (-39 / 128), (-19 / 64), (37 / 64), (19 / 32), (47 / 64), (3 / 4), (23 / 64), (3 / 8)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLRRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLRRRL : Exterior false true false (⟨(-5 / 32), (-19 / 128), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (47 / 64), (3 / 4), (23 / 64), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-19 / 128), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (47 / 64), (3 / 4), (23 / 64), (3 / 8)⟩ : Box) 1 = (⟨(-5 / 32), (-19 / 128), (-5 / 16), (-39 / 128), (37 / 64), (19 / 32), (47 / 64), (3 / 4), (23 / 64), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-19 / 128), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (47 / 64), (3 / 4), (23 / 64), (3 / 8)⟩ : Box) 1 = (⟨(-5 / 32), (-19 / 128), (-39 / 128), (-19 / 64), (37 / 64), (19 / 32), (47 / 64), (3 / 4), (23 / 64), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-19 / 128), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (47 / 64), (3 / 4), (23 / 64), (3 / 8)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLRRRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (25 / 192) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (-53 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.witness (13 / 96) false)
          (Tree.witness (-55 / 192) true))
        (Tree.witness (13 / 96) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (13 / 96) false)
          (Tree.split
            (Tree.witness (-53 / 192) true)
            (Tree.witness (13 / 96) false)))
        (Tree.witness (13 / 96) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-125 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-53 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-125 / 192) true)
                    (Tree.witness (-9 / 32) true))
                  (Tree.split
                    (Tree.witness (-31 / 48) true)
                    (Tree.witness (-9 / 32) true)))
                (Tree.split
                  (Tree.witness (-31 / 48) true)
                  (Tree.split
                    (Tree.witness (-21 / 32) true)
                    (Tree.witness (-53 / 192) true)))))
            (Tree.split
              (Tree.split
                (Tree.witness (-9 / 32) true)
                (Tree.witness (-31 / 48) true))
              (Tree.witness (-31 / 48) true))))
        (Tree.split
          (Tree.witness (25 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.split
                (Tree.witness (13 / 96) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-21 / 32) true)
                    (Tree.witness (-9 / 32) true))
                  (Tree.witness (13 / 96) false))))
            (Tree.witness (25 / 192) false))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLRRRR : Exterior false true false (⟨(-19 / 128), (-9 / 64), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (47 / 64), (3 / 4), (23 / 64), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-19 / 128), (-9 / 64), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (47 / 64), (3 / 4), (23 / 64), (3 / 8)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLRRR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (47 / 64), (3 / 4), (23 / 64), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (47 / 64), (3 / 4), (23 / 64), (3 / 8)⟩ : Box) 0 = (⟨(-5 / 32), (-19 / 128), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (47 / 64), (3 / 4), (23 / 64), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (47 / 64), (3 / 4), (23 / 64), (3 / 8)⟩ : Box) 0 = (⟨(-19 / 128), (-9 / 64), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (47 / 64), (3 / 4), (23 / 64), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (47 / 64), (3 / 4), (23 / 64), (3 / 8)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLRR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (47 / 64), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (47 / 64), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) 4 = (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (47 / 64), (3 / 4), (11 / 32), (23 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (47 / 64), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) 4 = (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (47 / 64), (3 / 4), (23 / 64), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (47 / 64), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) 3 = (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (23 / 32), (47 / 64), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) 3 = (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (47 / 64), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) 2 = (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (9 / 16), (37 / 64), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) 2 = (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 43) true)
        (Tree.split
          (Tree.split
            (Tree.witness (13 / 96) false)
            (Tree.witness (-127 / 192) true))
          (Tree.witness (-127 / 192) true)))
      (Tree.witness (192 / 43) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (13 / 96) false)
          (Tree.witness (192 / 43) true))
        (Tree.witness (25 / 192) false))
      (Tree.witness (48 / 11) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLRL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (9 / 16), (37 / 64), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (9 / 16), (37 / 64), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-21 / 32) true)
      (Tree.split
        (Tree.witness (48 / 11) true)
        (Tree.split
          (Tree.split
            (Tree.witness (48 / 11) true)
            (Tree.witness (-125 / 192) true))
          (Tree.witness (-125 / 192) true))))
    (Tree.split
      (Tree.witness (-31 / 48) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 11) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (48 / 11) true)
                  (Tree.witness (13 / 96) false))
                (Tree.witness (48 / 11) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-31 / 48) true)
                (Tree.witness (48 / 11) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 143) false)
                  (Tree.witness (-21 / 32) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (48 / 11) true)
                      (Tree.witness (-192 / 143) false))
                    (Tree.witness (48 / 11) true))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (48 / 11) true)
                        (Tree.split
                          (Tree.witness (13 / 96) false)
                          (Tree.witness (-53 / 192) true)))
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-21 / 32) true)
                          (Tree.witness (48 / 11) true))
                        (Tree.split
                          (Tree.witness (-125 / 192) true)
                          (Tree.split
                            (Tree.split
                              (Tree.witness (-9 / 32) true)
                              (Tree.witness (48 / 11) true))
                            (Tree.split
                              (Tree.witness (-53 / 192) true)
                              (Tree.witness (-125 / 192) true))))))
                    (Tree.witness (48 / 11) true))))))
          (Tree.witness (48 / 11) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-125 / 192) true)
                (Tree.witness (48 / 11) true))
              (Tree.witness (9 / 64) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-2 / 3) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (48 / 11) true)
                      (Tree.witness (-21 / 32) true))
                    (Tree.witness (-21 / 32) true))
                  (Tree.witness (-21 / 32) true)))
              (Tree.split
                (Tree.witness (-127 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-21 / 32) true)
                          (Tree.witness (48 / 11) true))
                        (Tree.witness (13 / 96) false))
                      (Tree.witness (-125 / 192) true))
                    (Tree.witness (-125 / 192) true))
                  (Tree.witness (-21 / 32) true)))))
          (Tree.split
            (Tree.witness (48 / 11) true)
            (Tree.witness (-127 / 192) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLRR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (37 / 64), (19 / 32), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (37 / 64), (19 / 32), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) 2 = (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (9 / 16), (37 / 64), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) 2 = (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (37 / 64), (19 / 32), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) 1 = (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) 1 = (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (1 / 8) false)
          (Tree.split
            (Tree.split
              (Tree.witness (13 / 96) false)
              (Tree.split
                (Tree.witness (13 / 96) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (25 / 192) false)
                    (Tree.witness (48 / 11) true))
                  (Tree.witness (25 / 192) false))))
            (Tree.witness (1 / 8) false)))
        (Tree.witness (1 / 8) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-127 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (13 / 96) false)
                    (Tree.witness (-55 / 192) true))
                  (Tree.witness (13 / 96) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-21 / 32) true)
                    (Tree.split
                      (Tree.witness (-9 / 32) true)
                      (Tree.witness (-31 / 48) true)))
                  (Tree.split
                    (Tree.witness (-21 / 32) true)
                    (Tree.split
                      (Tree.witness (-9 / 32) true)
                      (Tree.witness (25 / 192) false)))))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-21 / 32) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-9 / 32) true)
                          (Tree.witness (-31 / 48) true))
                        (Tree.witness (-31 / 48) true))
                      (Tree.witness (-125 / 192) true)))
                  (Tree.witness (13 / 96) false))
                (Tree.witness (-125 / 192) true)))
            (Tree.witness (13 / 96) false)))
        (Tree.witness (13 / 96) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-127 / 192) true)
          (Tree.split
            (Tree.witness (192 / 43) true)
            (Tree.witness (25 / 192) false)))
        (Tree.witness (25 / 192) false))
      (Tree.split
        (Tree.witness (-21 / 32) true)
        (Tree.split
          (Tree.witness (-65 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25 / 192) false)
                (Tree.witness (-127 / 192) true))
              (Tree.witness (-2 / 3) true))
            (Tree.witness (-2 / 3) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRR : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-9 / 64), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) 0 = (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) 0 = (⟨(-9 / 64), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLRR)

public theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLR_checked : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLLR

end CFM.Six.PhaseCover
