module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover3RLRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192 / 49) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (35 / 192) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (139 / 192) false)))
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.split
                            (Tree.witness (143 / 192) false)
                            (Tree.witness (15679283 / 100000000) false)))))
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.split
                (Tree.witness (64 / 15) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (17 / 24) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (4) false)
                          (Tree.witness (67 / 96) false))
                        (Tree.witness (133 / 192) false)))
                    (Tree.split
                      (Tree.witness (35 / 48) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (192 / 49) false)
                          (Tree.witness (47 / 64) false))
                        (Tree.witness (23 / 32) false))))
                  (Tree.witness (24 / 17) true))))
            (Tree.split
              (Tree.witness (11 / 64) false)
              (Tree.witness (24 / 7) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-137 / 192) true)
              (Tree.split
                (Tree.witness (96 / 25) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (145 / 192) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (7 / 48) false))
                        (Tree.witness (192 / 55) false)))
                    (Tree.split
                      (Tree.witness (151 / 192) false)
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (96 / 29) false))))
                  (Tree.witness (15679283 / 100000000) false))))
            (Tree.split
              (Tree.witness (31 / 192) false)
              (Tree.split
                (Tree.witness (96 / 25) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (64 / 19) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (192 / 55) false))
                      (Tree.witness (192 / 59) false)))
                  (Tree.witness (15679283 / 100000000) false))))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (4) false))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (192 / 49) false)))
          (Tree.split
            (Tree.witness (-137 / 192) true)
            (Tree.witness (15679283 / 100000000) false)))))
    (Tree.witness (16 / 5) false))

private theorem cover3RLRRLLLL : Exterior true false false (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true false false (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 cover3RLRRLLLLTree (by decide +kernel)

private def cover3RLRRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (43 / 192) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (16 / 5) false))
            (Tree.witness (31 / 192) false))
          (Tree.witness (11 / 64) false))
        (Tree.witness (15679283 / 100000000) false)))
    (Tree.witness (192 / 59) false))

private theorem cover3RLRRLLLR : Exterior true false false (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true false false (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) 3 cover3RLRRLLLRTree (by decide +kernel)


private theorem cover3RLRRLLL : Exterior true false false (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover3RLRRLLLL) (hr.symm ▸ cover3RLRRLLLR)

private def cover3RLRRLLRLTree : Tree :=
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
                    (Tree.witness (43 / 192) false)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-133 / 192) true))
              (Tree.witness (96 / 25) false)))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-41 / 64) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-23 / 32) true)
            (Tree.split
              (Tree.witness (-25 / 32) true)
              (Tree.split
                (Tree.witness (24 / 7) false)
                (Tree.witness (-71 / 96) true))))
          (Tree.witness (-37 / 48) true))
        (Tree.witness (-73 / 96) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 17) false)
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (145 / 192) false)
                  (Tree.witness (-3 / 4) true)))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (67 / 96) false)
                  (Tree.witness (-71 / 96) true))))
            (Tree.witness (16 / 5) false))
          (Tree.witness (-47 / 64) true))
        (Tree.witness (-137 / 192) true))))

private theorem cover3RLRRLLRL : Exterior true false false (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true false false (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 cover3RLRRLLRLTree (by decide +kernel)

private def cover3RLRRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (37 / 192) false)
              (Tree.witness (192 / 53) false))
            (Tree.witness (13 / 64) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 7) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-73 / 96) true))
              (Tree.witness (-64 / 3) true))
            (Tree.split
              (Tree.witness (13 / 64) false)
              (Tree.witness (-24) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 55) false)
            (Tree.witness (11 / 64) false))
          (Tree.split
            (Tree.witness (-21 / 32) true)
            (Tree.split
              (Tree.witness (11 / 64) false)
              (Tree.split
                (Tree.witness (-64 / 3) true)
                (Tree.witness (37 / 192) false))))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (192 / 59) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.witness (-51 / 64) true)
                      (Tree.witness (15679283 / 100000000) false)))
                  (Tree.witness (15679283 / 100000000) false))))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.witness (-35 / 48) true)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (1 / 6) false)
                    (Tree.witness (-48) true))
                  (Tree.witness (1 / 6) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-167 / 192) true))
                  (Tree.witness (15679283 / 100000000) false))))))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-151 / 192) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 7) true)
        (Tree.witness (24 / 7) false))
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 21) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 31) false)
                (Tree.witness (-71 / 96) true))
              (Tree.witness (192 / 65) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-48) true)
                (Tree.witness (8 / 3) false))
              (Tree.witness (32 / 11) false))))
        (Tree.witness (32 / 11) false))))

private theorem cover3RLRRLLRR : Exterior true false false (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true false false (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) 3 cover3RLRRLLRRTree (by decide +kernel)


private theorem cover3RLRRLLR : Exterior true false false (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover3RLRRLLRL) (hr.symm ▸ cover3RLRRLLRR)


private theorem cover3RLRRLL : Exterior true false false (⟨(0), (1 / 2), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1 / 2), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover3RLRRLLL) (hr.symm ▸ cover3RLRRLLR)

private def cover3RLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) false)
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 23) false)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (48 / 11) false)))
        (Tree.witness (4) false))
      (Tree.witness (16 / 5) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (96 / 25) false)
          (Tree.witness (-73 / 96) true))
        (Tree.witness (64 / 21) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 25) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-41 / 48) true)
                  (Tree.witness (192 / 49) false))
                (Tree.split
                  (Tree.witness (11 / 64) false)
                  (Tree.witness (48 / 13) false))))
            (Tree.witness (48 / 13) false))
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-167 / 192) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-57 / 64) true))))
        (Tree.witness (192 / 59) false))))

private theorem cover3RLRRLR : Exterior true false false (⟨(1 / 2), (1), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true false false (⟨(1 / 2), (1), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 cover3RLRRLRTree (by decide +kernel)


private theorem cover3RLRRL : Exterior true false false (⟨(0), (1), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(0), (1 / 2), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(1 / 2), (1), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover3RLRRLL) (hr.symm ▸ cover3RLRRLR)

public theorem cover3RLRRL_checked : Exterior true false false (⟨(0), (1), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) := cover3RLRRL
private def cover5LLRRRRRLLLRLRRLLLRRRRLRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 77) true)
        (Tree.split
          (Tree.witness (-48 / 19) true)
          (Tree.split
            (Tree.witness (-32 / 13) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-7 / 12) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-37 / 64) true)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-55 / 96) true)))))
      (Tree.witness (-48 / 19) true))
    (Tree.witness (-192 / 79) true))

private theorem cover5LLRRRRRLLLRLRRLLLRRRRLRLLLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-1 / 2), (-15 / 32), (7 / 16), (1 / 2), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-1 / 2), (-15 / 32), (7 / 16), (1 / 2), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) 2 cover5LLRRRRRLLLRLRRLLLRRRRLRLLLLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRLLLRRRRLRLLLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-115 / 192) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-37 / 64) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-109 / 192) true)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-9 / 16) true))
        (Tree.split
          (Tree.witness (16 / 3) true)
          (Tree.witness (-113 / 192) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-55 / 96) true)
            (Tree.split
              (Tree.witness (-19 / 32) true)
              (Tree.witness (-9 / 32) true)))
          (Tree.witness (-19 / 32) true))
        (Tree.witness (-113 / 192) true))))

private theorem cover5LLRRRRRLLLRLRRLLLRRRRLRLLLRLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (3 / 8), (13 / 32), (1 / 8), (3 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (3 / 8), (13 / 32), (1 / 8), (3 / 16)⟩ : Box) 4 cover5LLRRRRRLLLRLRRLLLRRRRLRLLLRLLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRLLLRRRRLRLLLRLRLTree : Tree :=
  (Tree.witness (-19 / 32) true)

private theorem cover5LLRRRRRLLLRLRRLLLRRRRLRLLLRLRL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (13 / 32), (7 / 16), (1 / 8), (5 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (13 / 32), (7 / 16), (1 / 8), (5 / 32)⟩ : Box) 0 cover5LLRRRRRLLLRLRRLLLRRRRLRLLLRLRLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRLLLRRRRLRLLLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 77) true)
              (Tree.witness (-37 / 64) true))
            (Tree.witness (-37 / 64) true))
          (Tree.split
            (Tree.witness (-13 / 48) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-55 / 96) true)
                  (Tree.split
                    (Tree.witness (-113 / 192) true)
                    (Tree.witness (-1638027 / 6250000) true)))))))
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 19) true)
            (Tree.split
              (Tree.witness (-192 / 77) true)
              (Tree.witness (-113 / 192) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (192 / 37) true)
                (Tree.witness (-192 / 77) true)))
            (Tree.split
              (Tree.witness (-48 / 19) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 37) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (96 / 19) true)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (-37 / 64) true)))
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-48 / 19) true))))))
      (Tree.witness (-192 / 77) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-113 / 192) true)
          (Tree.witness (16 / 3) true))
        (Tree.split
          (Tree.witness (-7 / 12) true)
          (Tree.split
            (Tree.witness (192 / 37) true)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 37) true)
                (Tree.split
                  (Tree.witness (-7 / 12) true)
                  (Tree.split
                    (Tree.witness (-19 / 32) true)
                    (Tree.witness (192 / 37) true))))
              (Tree.witness (192 / 37) true)))))
      (Tree.witness (-55 / 96) true)))

private theorem cover5LLRRRRRLLLRLRRLLLRRRRLRLLLRLRRL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (13 / 32), (7 / 16), (5 / 32), (3 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (13 / 32), (7 / 16), (5 / 32), (3 / 16)⟩ : Box) 1 cover5LLRRRRRLLLRLRRLLLRRRRLRLLLRLRRLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRLLLRRRRLRLLLRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-19 / 32) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (96 / 19) true)
                (Tree.witness (-113 / 192) true)))
            (Tree.split
              (Tree.witness (-13 / 48) true)
              (Tree.witness (-113 / 192) true))))
        (Tree.split
          (Tree.witness (-113 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-192 / 77) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-113 / 192) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-7 / 12) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-37 / 64) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-7 / 12) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-7 / 12) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-19 / 32) true))))))
      (Tree.witness (-7 / 12) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-7 / 12) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 19) true)
                (Tree.witness (-19 / 32) true))
              (Tree.witness (-113 / 192) true))
            (Tree.witness (-19 / 32) true))))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRLLLRLRRLLLRRRRLRLLLRLRRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (13 / 32), (7 / 16), (5 / 32), (3 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (13 / 32), (7 / 16), (5 / 32), (3 / 16)⟩ : Box) 1 cover5LLRRRRRLLLRLRRLLLRRRRLRLLLRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLRLRRLLLRRRRLRLLLRLRR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (13 / 32), (7 / 16), (5 / 32), (3 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (13 / 32), (7 / 16), (5 / 32), (3 / 16)⟩ : Box) 0 = (⟨(-3 / 16), (-11 / 64), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (13 / 32), (7 / 16), (5 / 32), (3 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (13 / 32), (7 / 16), (5 / 32), (3 / 16)⟩ : Box) 0 = (⟨(-11 / 64), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (13 / 32), (7 / 16), (5 / 32), (3 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (13 / 32), (7 / 16), (5 / 32), (3 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLRLLLRLRRL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLRLLLRLRRR)


private theorem cover5LLRRRRRLLLRLRRLLLRRRRLRLLLRLR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (13 / 32), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (13 / 32), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) 4 = (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (13 / 32), (7 / 16), (1 / 8), (5 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (13 / 32), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) 4 = (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (13 / 32), (7 / 16), (5 / 32), (3 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (13 / 32), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLRLLLRLRL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLRLLLRLRR)


private theorem cover5LLRRRRRLLLRLRRLLLRRRRLRLLLRL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) 3 = (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (3 / 8), (13 / 32), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) 3 = (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (13 / 32), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLRLLLRLL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLRLLLRLR)

private def cover5LLRRRRRLLLRLRRLLLRRRRLRLLLRRTree : Tree :=
  (Tree.witness (-7 / 12) true)

private theorem cover5LLRRRRRLLLRLRRLLLRRRRLRLLLRR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (15 / 32), (1 / 2), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (15 / 32), (1 / 2), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) 3 cover5LLRRRRRLLLRLRRLLLRRRRLRLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLRLRRLLLRRRRLRLLLR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (1 / 2), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (1 / 2), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) 2 = (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (1 / 2), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) 2 = (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (15 / 32), (1 / 2), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (1 / 2), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLRLLLRL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLRLLLRR)


private theorem cover5LLRRRRRLLLRLRRLLLRRRRLRLLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) 1 = (⟨(-3 / 16), (-5 / 32), (-1 / 2), (-15 / 32), (7 / 16), (1 / 2), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) 1 = (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (1 / 2), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLRLLLL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLRLLLR)

private def cover5LLRRRRRLLLRLRRLLLRRRRLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-29 / 48) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 77) true)
              (Tree.witness (-9 / 16) true))
            (Tree.witness (-55 / 96) true)))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-32 / 13) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-9 / 32) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-113 / 192) true)))
            (Tree.witness (15679283 / 100000000) false))))
      (Tree.witness (-19 / 32) true))
    (Tree.witness (-37 / 64) true))

private theorem cover5LLRRRRRLLLRLRRLLLRRRRLRLLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) 1 cover5LLRRRRRLLLRLRRLLLRRRRLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLRLRRLLLRRRRLRLL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) 0 = (⟨(-3 / 16), (-5 / 32), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) 0 = (⟨(-5 / 32), (-1 / 8), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLRLLL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLRLLR)

private def cover5LLRRRRRLLLRLRRLLLRRRRLRLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-19 / 64) true)
    (Tree.split
      (Tree.split
        (Tree.witness (-5 / 16) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-55 / 192) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (192 / 37) true))
                      (Tree.split
                        (Tree.witness (-9 / 32) true)
                        (Tree.witness (96 / 19) true)))
                    (Tree.witness (-1638027 / 6250000) true)))))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-7 / 24) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 37) true)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (192 / 37) true)))
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-37 / 64) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-53 / 192) true)
                        (Tree.witness (-7 / 12) true))
                      (Tree.witness (-113 / 192) true))
                    (Tree.witness (-1638027 / 6250000) true))))))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-59 / 192) true)
            (Tree.witness (-53 / 96) true))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 77) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-7 / 12) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-64 / 25) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-48 / 19) true)))
            (Tree.split
              (Tree.witness (-48 / 19) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-37 / 64) true)
                  (Tree.split
                    (Tree.witness (-115 / 192) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-19 / 32) true))))
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRLLLRLRRLLLRRRRLRLRL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (3 / 8), (7 / 16), (3 / 16), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (3 / 8), (7 / 16), (3 / 16), (1 / 4)⟩ : Box) 1 cover5LLRRRRRLLLRLRRLLLRRRRLRLRLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRLLLRRRRLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.witness (-1 / 3) true)
        (Tree.split
          (Tree.witness (-48 / 19) true)
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-59 / 192) true)
            (Tree.split
              (Tree.witness (-61 / 192) true)
              (Tree.witness (-37 / 64) true)))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-29 / 96) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-55 / 192) true)
                      (Tree.witness (-19 / 32) true))
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-55 / 96) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-9 / 32) true)
                        (Tree.witness (-7 / 12) true))
                      (Tree.witness (-7 / 12) true))
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.split
                  (Tree.witness (-55 / 96) true)
                  (Tree.split
                    (Tree.witness (-115 / 192) true)
                    (Tree.witness (-1638027 / 6250000) true)))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.split
                  (Tree.witness (-37 / 64) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-115 / 192) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-19 / 32) true))))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-7 / 12) true)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-37 / 64) true)
                  (Tree.split
                    (Tree.witness (-29 / 48) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-115 / 192) true))
              (Tree.witness (-19 / 32) true))
            (Tree.witness (-115 / 192) true))
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRLLLRLRRLLLRRRRLRLRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (3 / 8), (7 / 16), (3 / 16), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (3 / 8), (7 / 16), (3 / 16), (1 / 4)⟩ : Box) 1 cover5LLRRRRRLLLRLRRLLLRRRRLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLRLRRLLLRRRRLRLR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (3 / 8), (7 / 16), (3 / 16), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (3 / 8), (7 / 16), (3 / 16), (1 / 4)⟩ : Box) 0 = (⟨(-3 / 16), (-5 / 32), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (3 / 8), (7 / 16), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (3 / 8), (7 / 16), (3 / 16), (1 / 4)⟩ : Box) 0 = (⟨(-5 / 32), (-1 / 8), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (3 / 8), (7 / 16), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (3 / 8), (7 / 16), (3 / 16), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLRLRL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLRLRR)


private theorem cover5LLRRRRRLLLRLRRLLLRRRRLRL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (3 / 8), (7 / 16), (1 / 8), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (3 / 8), (7 / 16), (1 / 8), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (3 / 8), (7 / 16), (1 / 8), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (3 / 8), (7 / 16), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (3 / 8), (7 / 16), (1 / 8), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLRLL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLRLR)

private def cover5LLRRRRRLLLRLRRLLLRRRRLRRLLLTree : Tree :=
  (Tree.witness (-192 / 77) true)

private theorem cover5LLRRRRRLLLRLRRLLLRRRRLRRLLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-1 / 2), (-15 / 32), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-1 / 2), (-15 / 32), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) 2 cover5LLRRRRRLLLRLRRLLLRRRRLRRLLLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRLLLRRRRLRRLLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-192 / 77) true)
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRLLLRLRRLLLRRRRLRRLLRLLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (7 / 16), (15 / 32), (1 / 8), (5 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (7 / 16), (15 / 32), (1 / 8), (5 / 32)⟩ : Box) 0 cover5LLRRRRRLLLRLRRLLLRRRRLRRLLRLLLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRLLLRRRRLRRLLRLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 77) true)
          (Tree.witness (31 / 192) false))
        (Tree.split
          (Tree.witness (-48 / 19) true)
          (Tree.split
            (Tree.witness (-192 / 77) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (1 / 6) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (1 / 6) false))
              (Tree.witness (-48 / 19) true)))))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.witness (-48 / 19) true)
          (Tree.witness (31 / 192) false))))
    (Tree.witness (-192 / 77) true))

private theorem cover5LLRRRRRLLLRLRRLLLRRRRLRRLLRLLRLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-15 / 32), (-29 / 64), (7 / 16), (15 / 32), (7 / 16), (15 / 32), (5 / 32), (3 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-15 / 32), (-29 / 64), (7 / 16), (15 / 32), (7 / 16), (15 / 32), (5 / 32), (3 / 16)⟩ : Box) 2 cover5LLRRRRRLLLRLRRLLLRRRRLRRLLRLLRLLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRLLLRRRRLRRLLRLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-115 / 192) true)
                (Tree.witness (192 / 37) true))
              (Tree.witness (31 / 192) false))
            (Tree.witness (-19 / 32) true))
          (Tree.witness (-19 / 32) true))
        (Tree.witness (-19 / 32) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 37) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 19) true)
                (Tree.witness (192 / 37) true))
              (Tree.witness (-64 / 25) true)))
          (Tree.witness (192 / 37) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 37) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (96 / 19) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-19 / 32) true)
                (Tree.split
                  (Tree.witness (96 / 19) true)
                  (Tree.witness (-37 / 64) true)))
              (Tree.split
                (Tree.witness (-113 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-48 / 19) true)
                    (Tree.witness (96 / 19) true))
                  (Tree.split
                    (Tree.witness (-64 / 25) true)
                    (Tree.witness (-7 / 12) true))))))
          (Tree.split
            (Tree.witness (192 / 37) true)
            (Tree.witness (-37 / 64) true)))))
    (Tree.split
      (Tree.witness (31 / 192) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (31 / 192) false)
                (Tree.witness (96 / 19) true))
              (Tree.witness (31 / 192) false))
            (Tree.witness (-48 / 19) true))
          (Tree.split
            (Tree.witness (96 / 19) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 19) true)
                  (Tree.witness (-19 / 32) true))
                (Tree.witness (192 / 37) true))
              (Tree.split
                (Tree.witness (31 / 192) false)
                (Tree.split
                  (Tree.witness (96 / 19) true)
                  (Tree.witness (31 / 192) false))))))
        (Tree.split
          (Tree.witness (31 / 192) false)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (96 / 19) true)
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (15679283 / 100000000) false)))))))

private theorem cover5LLRRRRRLLLRLRRLLLRRRRLRRLLRLLRLRL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-29 / 64), (-7 / 16), (7 / 16), (29 / 64), (7 / 16), (15 / 32), (5 / 32), (3 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-29 / 64), (-7 / 16), (7 / 16), (29 / 64), (7 / 16), (15 / 32), (5 / 32), (3 / 16)⟩ : Box) 3 cover5LLRRRRRLLLRLRRLLLRRRRLRRLLRLLRLRLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRLLLRRRRLRRLLRLLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 19) true)
          (Tree.witness (-7 / 12) true))
        (Tree.witness (-113 / 192) true)))
    (Tree.split
      (Tree.witness (-29 / 48) true)
      (Tree.split
        (Tree.witness (-64 / 25) true)
        (Tree.split
          (Tree.witness (-48 / 19) true)
          (Tree.witness (-19 / 32) true)))))

private theorem cover5LLRRRRRLLLRLRRLLLRRRRLRRLLRLLRLRR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-29 / 64), (-7 / 16), (29 / 64), (15 / 32), (7 / 16), (15 / 32), (5 / 32), (3 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-29 / 64), (-7 / 16), (29 / 64), (15 / 32), (7 / 16), (15 / 32), (5 / 32), (3 / 16)⟩ : Box) 3 cover5LLRRRRRLLLRLRRLLLRRRRLRRLLRLLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLRLRRLLLRRRRLRRLLRLLRLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-29 / 64), (-7 / 16), (7 / 16), (15 / 32), (7 / 16), (15 / 32), (5 / 32), (3 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-29 / 64), (-7 / 16), (7 / 16), (15 / 32), (7 / 16), (15 / 32), (5 / 32), (3 / 16)⟩ : Box) 2 = (⟨(-3 / 16), (-11 / 64), (-29 / 64), (-7 / 16), (7 / 16), (29 / 64), (7 / 16), (15 / 32), (5 / 32), (3 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-29 / 64), (-7 / 16), (7 / 16), (15 / 32), (7 / 16), (15 / 32), (5 / 32), (3 / 16)⟩ : Box) 2 = (⟨(-3 / 16), (-11 / 64), (-29 / 64), (-7 / 16), (29 / 64), (15 / 32), (7 / 16), (15 / 32), (5 / 32), (3 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-29 / 64), (-7 / 16), (7 / 16), (15 / 32), (7 / 16), (15 / 32), (5 / 32), (3 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLRRLLRLLRLRL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLRRLLRLLRLRR)


private theorem cover5LLRRRRRLLLRLRRLLLRRRRLRRLLRLLRL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (7 / 16), (15 / 32), (5 / 32), (3 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (7 / 16), (15 / 32), (5 / 32), (3 / 16)⟩ : Box) 1 = (⟨(-3 / 16), (-11 / 64), (-15 / 32), (-29 / 64), (7 / 16), (15 / 32), (7 / 16), (15 / 32), (5 / 32), (3 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (7 / 16), (15 / 32), (5 / 32), (3 / 16)⟩ : Box) 1 = (⟨(-3 / 16), (-11 / 64), (-29 / 64), (-7 / 16), (7 / 16), (15 / 32), (7 / 16), (15 / 32), (5 / 32), (3 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (7 / 16), (15 / 32), (5 / 32), (3 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLRRLLRLLRLL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLRRLLRLLRLR)

private def cover5LLRRRRRLLLRLRRLLLRRRRLRRLLRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 19) true)
              (Tree.split
                (Tree.witness (31 / 192) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (15679283 / 100000000) false)))
                  (Tree.witness (15679283 / 100000000) false))))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (-48 / 19) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (31 / 192) false)
                (Tree.witness (-7 / 12) true))
              (Tree.split
                (Tree.witness (31 / 192) false)
                (Tree.witness (-115 / 192) true)))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (-115 / 192) true)))

private theorem cover5LLRRRRRLLLRLRRLLLRRRRLRRLLRLLRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (7 / 16), (15 / 32), (5 / 32), (3 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (7 / 16), (15 / 32), (5 / 32), (3 / 16)⟩ : Box) 1 cover5LLRRRRRLLLRLRRLLLRRRRLRRLLRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLRLRRLLLRRRRLRRLLRLLR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (7 / 16), (15 / 32), (5 / 32), (3 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (7 / 16), (15 / 32), (5 / 32), (3 / 16)⟩ : Box) 0 = (⟨(-3 / 16), (-11 / 64), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (7 / 16), (15 / 32), (5 / 32), (3 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (7 / 16), (15 / 32), (5 / 32), (3 / 16)⟩ : Box) 0 = (⟨(-11 / 64), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (7 / 16), (15 / 32), (5 / 32), (3 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (7 / 16), (15 / 32), (5 / 32), (3 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLRRLLRLLRL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLRRLLRLLRR)


private theorem cover5LLRRRRRLLLRLRRLLLRRRRLRRLLRLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (7 / 16), (15 / 32), (1 / 8), (3 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (7 / 16), (15 / 32), (1 / 8), (3 / 16)⟩ : Box) 4 = (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (7 / 16), (15 / 32), (1 / 8), (5 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (7 / 16), (15 / 32), (1 / 8), (3 / 16)⟩ : Box) 4 = (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (7 / 16), (15 / 32), (5 / 32), (3 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (7 / 16), (15 / 32), (1 / 8), (3 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLRRLLRLLL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLRRLLRLLR)

private def cover5LLRRRRRLLLRLRRLLLRRRRLRRLLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (15679283 / 100000000) false)
    (Tree.split
      (Tree.split
        (Tree.witness (-64 / 25) true)
        (Tree.split
          (Tree.witness (31 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-64 / 25) true)
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false))))
      (Tree.witness (15679283 / 100000000) false)))

private theorem cover5LLRRRRRLLLRLRRLLLRRRRLRRLLRLR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) 4 cover5LLRRRRRLLLRLRRLLLRRRRLRRLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLRLRRLLLRRRRLRRLLRL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) 3 = (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (7 / 16), (15 / 32), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) 3 = (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLRRLLRLL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLRRLLRLR)

private def cover5LLRRRRRLLLRLRRLLLRRRRLRRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.witness (-48 / 19) true)
        (Tree.witness (-115 / 192) true)))
    (Tree.witness (-48 / 19) true))

private theorem cover5LLRRRRRLLLRLRRLLLRRRRLRRLLRR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (15 / 32), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (15 / 32), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) 3 cover5LLRRRRRLLLRLRRLLLRRRRLRRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLRLRRLLLRRRRLRRLLR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) 2 = (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) 2 = (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (15 / 32), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLRRLLRL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLRRLLRR)


private theorem cover5LLRRRRRLLLRLRRLLLRRRRLRRLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) 1 = (⟨(-3 / 16), (-5 / 32), (-1 / 2), (-15 / 32), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) 1 = (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLRRLLL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLRRLLR)

private def cover5LLRRRRRLLLRLRRLLLRRRRLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.witness (-32 / 13) true))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRLLLRLRRLLLRRRRLRRLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) 1 cover5LLRRRRRLLLRLRRLLLRRRRLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLRLRRLLLRRRRLRRL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) 0 = (⟨(-3 / 16), (-5 / 32), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) 0 = (⟨(-5 / 32), (-1 / 8), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLRRLL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLRRLR)

private def cover5LLRRRRRLLLRLRRLLLRRRRLRRRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.witness (-50000000 / 18699419) true))

private theorem cover5LLRRRRRLLLRLRRLLLRRRRLRRRLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-1 / 2), (-15 / 32), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-1 / 2), (-15 / 32), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 2 cover5LLRRRRRLLLRLRRLLLRRRRLRRRLLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRLLLRRRRLRRRLRLLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 37) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (192 / 37) true)))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (96 / 19) true))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (192 / 37) true)
                (Tree.split
                  (Tree.witness (96 / 19) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (96 / 19) true)
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (-1638027 / 6250000) true))))))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 19) true)
              (Tree.split
                (Tree.witness (192 / 37) true)
                (Tree.witness (-64 / 25) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-48 / 19) true))
              (Tree.split
                (Tree.witness (96 / 19) true)
                (Tree.split
                  (Tree.witness (-7 / 12) true)
                  (Tree.split
                    (Tree.witness (-115 / 192) true)
                    (Tree.witness (-1638027 / 6250000) true))))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 19) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 19) true)
                  (Tree.split
                    (Tree.witness (-64 / 25) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-48 / 19) true)))
            (Tree.split
              (Tree.witness (-64 / 25) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-64 / 25) true)
                        (Tree.witness (96 / 19) true))
                      (Tree.witness (-7 / 12) true))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-64 / 25) true)
                        (Tree.split
                          (Tree.witness (96 / 19) true)
                          (Tree.witness (-113 / 192) true)))
                      (Tree.split
                        (Tree.witness (-64 / 25) true)
                        (Tree.witness (-113 / 192) true)))
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-64 / 25) true))))
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRLLLRLRRLLLRRRRLRRRLRLLLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (7 / 16), (15 / 32), (3 / 16), (7 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (7 / 16), (15 / 32), (3 / 16), (7 / 32)⟩ : Box) 1 cover5LLRRRRRLLLRLRRLLLRRRRLRRRLRLLLLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRLLLRRRRLRRRLRLLLRLTree : Tree :=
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
              (Tree.witness (-7 / 12) true))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.witness (-64 / 25) true)
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRLLLRLRRLLLRRRRLRRRLRLLLRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-15 / 32), (-29 / 64), (7 / 16), (15 / 32), (7 / 16), (15 / 32), (3 / 16), (7 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-15 / 32), (-29 / 64), (7 / 16), (15 / 32), (7 / 16), (15 / 32), (3 / 16), (7 / 32)⟩ : Box) 2 cover5LLRRRRRLLLRLRRLLLRRRRLRRRLRLLLRLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRLLLRRRRLRRRLRLLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (96 / 19) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.witness (192 / 37) true)
            (Tree.split
              (Tree.witness (96 / 19) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))))))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.split
            (Tree.witness (96 / 19) true)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRLLLRLRRLLLRRRRLRRRLRLLLRRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-29 / 64), (-7 / 16), (7 / 16), (29 / 64), (7 / 16), (15 / 32), (3 / 16), (7 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-29 / 64), (-7 / 16), (7 / 16), (29 / 64), (7 / 16), (15 / 32), (3 / 16), (7 / 32)⟩ : Box) 3 cover5LLRRRRRLLLRLRRLLLRRRRLRRRLRLLLRRLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRLLLRRRRLRRRLRLLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-53 / 192) true)
              (Tree.split
                (Tree.witness (-37 / 64) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-64 / 25) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-37 / 64) true)
              (Tree.split
                (Tree.witness (-115 / 192) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-19 / 32) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-7 / 12) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-115 / 192) true))
          (Tree.witness (-19 / 32) true)))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 25) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-48 / 19) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-19 / 32) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (15679283 / 100000000) false))))
            (Tree.witness (-7 / 12) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-113 / 192) true))
          (Tree.split
            (Tree.witness (31 / 192) false)
            (Tree.witness (-29 / 48) true))))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRLLLRLRRLLLRRRRLRRRLRLLLRRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-29 / 64), (-7 / 16), (29 / 64), (15 / 32), (7 / 16), (15 / 32), (3 / 16), (7 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-29 / 64), (-7 / 16), (29 / 64), (15 / 32), (7 / 16), (15 / 32), (3 / 16), (7 / 32)⟩ : Box) 3 cover5LLRRRRRLLLRLRRLLLRRRRLRRRLRLLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLRLRRLLLRRRRLRRRLRLLLRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-29 / 64), (-7 / 16), (7 / 16), (15 / 32), (7 / 16), (15 / 32), (3 / 16), (7 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-29 / 64), (-7 / 16), (7 / 16), (15 / 32), (7 / 16), (15 / 32), (3 / 16), (7 / 32)⟩ : Box) 2 = (⟨(-11 / 64), (-5 / 32), (-29 / 64), (-7 / 16), (7 / 16), (29 / 64), (7 / 16), (15 / 32), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-29 / 64), (-7 / 16), (7 / 16), (15 / 32), (7 / 16), (15 / 32), (3 / 16), (7 / 32)⟩ : Box) 2 = (⟨(-11 / 64), (-5 / 32), (-29 / 64), (-7 / 16), (29 / 64), (15 / 32), (7 / 16), (15 / 32), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-29 / 64), (-7 / 16), (7 / 16), (15 / 32), (7 / 16), (15 / 32), (3 / 16), (7 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLRRRLRLLLRRL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLRRRLRLLLRRR)


private theorem cover5LLRRRRRLLLRLRRLLLRRRRLRRRLRLLLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (7 / 16), (15 / 32), (3 / 16), (7 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (7 / 16), (15 / 32), (3 / 16), (7 / 32)⟩ : Box) 1 = (⟨(-11 / 64), (-5 / 32), (-15 / 32), (-29 / 64), (7 / 16), (15 / 32), (7 / 16), (15 / 32), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (7 / 16), (15 / 32), (3 / 16), (7 / 32)⟩ : Box) 1 = (⟨(-11 / 64), (-5 / 32), (-29 / 64), (-7 / 16), (7 / 16), (15 / 32), (7 / 16), (15 / 32), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (7 / 16), (15 / 32), (3 / 16), (7 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLRRRLRLLLRL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLRRRLRLLLRR)


private theorem cover5LLRRRRRLLLRLRRLLLRRRRLRRRLRLLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (7 / 16), (15 / 32), (3 / 16), (7 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (7 / 16), (15 / 32), (3 / 16), (7 / 32)⟩ : Box) 0 = (⟨(-3 / 16), (-11 / 64), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (7 / 16), (15 / 32), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (7 / 16), (15 / 32), (3 / 16), (7 / 32)⟩ : Box) 0 = (⟨(-11 / 64), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (7 / 16), (15 / 32), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (7 / 16), (15 / 32), (3 / 16), (7 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLRRRLRLLLL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLRRRLRLLLR)

private def cover5LLRRRRRLLLRLRRLLLRRRRLRRRLRLLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRLLLRLRRLLLRRRRLRRRLRLLR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (7 / 16), (15 / 32), (7 / 32), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (7 / 16), (15 / 32), (7 / 32), (1 / 4)⟩ : Box) 0 cover5LLRRRRRLLLRLRRLLLRRRRLRRRLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLRLRRLLLRRRRLRRRLRLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (7 / 16), (15 / 32), (3 / 16), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (7 / 16), (15 / 32), (3 / 16), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (7 / 16), (15 / 32), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (7 / 16), (15 / 32), (3 / 16), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (7 / 16), (15 / 32), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (7 / 16), (15 / 32), (3 / 16), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLRRRLRLLL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLRRRLRLLR)

private def cover5LLRRRRRLLLRLRRLLLRRRRLRRRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (-48 / 19) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (96 / 19) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (96 / 19) true)
                          (Tree.witness (31 / 192) false))
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-1638027 / 6250000) true)))))
                (Tree.split
                  (Tree.witness (-25 / 96) true)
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
                (Tree.witness (-96 / 37) true)
                (Tree.split
                  (Tree.witness (-48 / 19) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (31 / 192) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (31 / 192) false))
                    (Tree.witness (-64 / 25) true))))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 25) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-1638027 / 6250000) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (-64 / 25) true))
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
                  (Tree.witness (31 / 192) false)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.split
                          (Tree.witness (-64 / 25) true)
                          (Tree.witness (15679283 / 100000000) false)))
                      (Tree.witness (15679283 / 100000000) false))))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (15679283 / 100000000) false)))))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRLLLRLRRLLLRRRRLRRRLRLR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 4 cover5LLRRRRRLLLRLRRLLLRRRRLRRRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLRLRRLLLRRRRLRRRLRL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 3 = (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (7 / 16), (15 / 32), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 3 = (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLRRRLRLL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLRRRLRLR)

private def cover5LLRRRRRLLLRLRRLLLRRRRLRRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-64 / 25) true)
        (Tree.split
          (Tree.witness (-48 / 19) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-115 / 192) true)
                (Tree.witness (-55 / 192) true))
              (Tree.split
                (Tree.witness (-113 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-48 / 19) true)))
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-53 / 192) true)
                      (Tree.witness (-115 / 192) true))))))
            (Tree.witness (-7 / 12) true))))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-64 / 25) true)
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 25) true)
                (Tree.split
                  (Tree.witness (-64 / 25) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-115 / 192) true)
                          (Tree.witness (-1638027 / 6250000) true))
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (-1638027 / 6250000) true)))
                      (Tree.witness (-113 / 192) true)))))
              (Tree.witness (-96 / 37) true))
            (Tree.witness (-50000000 / 18699419) true))))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRLLLRLRRLLLRRRRLRRRLRR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (15 / 32), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (15 / 32), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 3 cover5LLRRRRRLLLRLRRLLLRRRRLRRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLRLRRLLLRRRRLRRRLR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 2 = (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 2 = (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (15 / 32), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLRRRLRL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLRRRLRR)


private theorem cover5LLRRRRRLLLRLRRLLLRRRRLRRRL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 1 = (⟨(-3 / 16), (-5 / 32), (-1 / 2), (-15 / 32), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 1 = (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLRRRLL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLRRRLR)

private def cover5LLRRRRRLLLRLRRLLLRRRRLRRRRLTree : Tree :=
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
    (Tree.witness (-64 / 25) true))

private theorem cover5LLRRRRRLLLRLRRLLLRRRRLRRRRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-1 / 2), (-15 / 32), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-1 / 2), (-15 / 32), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 2 cover5LLRRRRRLLLRLRRLLLRRRRLRRRRLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRLLLRRRRLRRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-37 / 64) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-19 / 32) true)
                (Tree.witness (-55 / 192) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (15679283 / 100000000) false))))))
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
              (Tree.witness (-113 / 192) true)
              (Tree.witness (15679283 / 100000000) false)))))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRLLLRLRRLLLRRRRLRRRRRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 3 cover5LLRRRRRLLLRLRRLLLRRRRLRRRRRLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRLLLRRRRLRRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 25) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-19 / 32) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-9 / 32) true)
                    (Tree.witness (-115 / 192) true))
                  (Tree.witness (-115 / 192) true))))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.witness (-7 / 12) true))
      (Tree.witness (-19 / 64) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 19) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-64 / 25) true)
                    (Tree.witness (-113 / 192) true))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-29 / 48) true)))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.witness (-13 / 48) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-53 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-29 / 48) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))))))))

private theorem cover5LLRRRRRLLLRLRRLLLRRRRLRRRRRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-15 / 32), (-7 / 16), (15 / 32), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-15 / 32), (-7 / 16), (15 / 32), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 3 cover5LLRRRRRLLLRLRRLLLRRRRLRRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLRLRRLLLRRRRLRRRRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-15 / 32), (-7 / 16), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-15 / 32), (-7 / 16), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 2 = (⟨(-5 / 32), (-1 / 8), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-15 / 32), (-7 / 16), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 2 = (⟨(-5 / 32), (-1 / 8), (-15 / 32), (-7 / 16), (15 / 32), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-15 / 32), (-7 / 16), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLRRRRRL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLRRRRRR)


private theorem cover5LLRRRRRLLLRLRRLLLRRRRLRRRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 1 = (⟨(-5 / 32), (-1 / 8), (-1 / 2), (-15 / 32), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 1 = (⟨(-5 / 32), (-1 / 8), (-15 / 32), (-7 / 16), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLRRRRL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLRRRRR)


private theorem cover5LLRRRRRLLLRLRRLLLRRRRLRRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 0 = (⟨(-3 / 16), (-5 / 32), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 0 = (⟨(-5 / 32), (-1 / 8), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLRRRL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLRRRR)


private theorem cover5LLRRRRRLLLRLRRLLLRRRRLRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLRRL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLRRR)


private theorem cover5LLRRRRRLLLRLRRLLLRRRRLR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 3 = (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (3 / 8), (7 / 16), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 3 = (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLRL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLRR)

public theorem cover5LLRRRRRLLLRLRRLLLRRRRLR_checked : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) := cover5LLRRRRRLLLRLRRLLLRRRRLR
private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 49) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-48 / 37) false))
            (Tree.witness (-50000000 / 38852541) false)))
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
                      (Tree.witness (-192 / 149) false))))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-48 / 37) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-48 / 37) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (29 / 192) false)
                          (Tree.witness (-1638027 / 6250000) true))
                        (Tree.witness (29 / 192) false))
                      (Tree.witness (-48 / 37) false))
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-48 / 37) false)
                          (Tree.split
                            (Tree.witness (-64 / 49) false)
                            (Tree.split
                              (Tree.split
                                (Tree.witness (-1638027 / 6250000) true)
                                (Tree.witness (-64 / 49) false))
                              (Tree.split
                                (Tree.split
                                  (Tree.split
                                    (Tree.witness (15679283 / 100000000) false)
                                    (Tree.witness (-1638027 / 6250000) true))
                                  (Tree.witness (29 / 192) false))
                                (Tree.witness (-64 / 49) false)))))
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.split
                            (Tree.witness (-64 / 49) false)
                            (Tree.witness (15679283 / 100000000) false))))
                      (Tree.witness (-48 / 37) false))))
                (Tree.witness (-17 / 64) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-48 / 37) false)
                  (Tree.witness (29 / 192) false))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-48 / 37) false))))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-48 / 37) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-192 / 149) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (29 / 192) false))
            (Tree.witness (-48 / 37) false))))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.witness (-192 / 149) false)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-13 / 48) true)
            (Tree.witness (-50000000 / 38852541) false)))))
    (Tree.witness (-64 / 49) false))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (35 / 64), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (35 / 64), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 2 = (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 2 = (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (35 / 64), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 149) false)
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-48 / 37) false))
              (Tree.witness (32 / 7) true))))
        (Tree.witness (-64 / 49) false))
      (Tree.witness (-50000000 / 38852541) false))
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 41) true)
        (Tree.split
          (Tree.witness (-192 / 149) false)
          (Tree.witness (32 / 7) true)))
      (Tree.witness (-50000000 / 38852541) false)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLLLL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLLLRLLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-64 / 49) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 49) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.witness (-64 / 49) false))
                  (Tree.witness (-48 / 37) false))
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.witness (-48 / 37) false)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (29 / 192) false)
                      (Tree.witness (32 / 7) true))
                    (Tree.witness (29 / 192) false))
                  (Tree.witness (-64 / 49) false))
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.witness (-64 / 49) false)))))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (-64 / 49) false)
              (Tree.witness (29 / 192) false))))
        (Tree.witness (-48 / 37) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 49) false)
            (Tree.witness (32 / 7) true))
          (Tree.split
            (Tree.witness (29 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 49) false)
                (Tree.witness (192 / 41) true))
              (Tree.split
                (Tree.witness (29 / 192) false)
                (Tree.witness (32 / 7) true)))))
        (Tree.witness (-48 / 37) false))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLLLRLLLL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (5 / 8), (81 / 128), (9 / 32), (37 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (5 / 8), (81 / 128), (9 / 32), (37 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLLLRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLLLRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (32 / 7) true)))
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.witness (-64 / 49) false))
      (Tree.split
        (Tree.witness (192 / 41) true)
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.witness (-64 / 49) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (32 / 7) true))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (32 / 7) true)))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.witness (-64 / 49) false))))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-64 / 49) false)
                        (Tree.witness (29 / 192) false))
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.split
                      (Tree.witness (29 / 192) false)
                      (Tree.witness (-1638027 / 6250000) true))))))
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-48 / 37) false)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.witness (-64 / 49) false))
                  (Tree.witness (-48 / 37) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.split
                      (Tree.witness (-48 / 37) false)
                      (Tree.witness (32 / 7) true)))
                  (Tree.witness (-48 / 37) false))))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.witness (-64 / 49) false)
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.split
        (Tree.witness (32 / 7) true)
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.split
                (Tree.witness (-64 / 49) false)
                (Tree.witness (32 / 7) true)))
            (Tree.witness (32 / 7) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLLLRLLLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (5 / 8), (81 / 128), (37 / 128), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (5 / 8), (81 / 128), (37 / 128), (19 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLLLRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLLLRLLL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (5 / 8), (81 / 128), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (5 / 8), (81 / 128), (9 / 32), (19 / 64)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (5 / 8), (81 / 128), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (5 / 8), (81 / 128), (9 / 32), (19 / 64)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (5 / 8), (81 / 128), (37 / 128), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (5 / 8), (81 / 128), (9 / 32), (19 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLLLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLLLRLLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLLLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-48 / 37) false)
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-48 / 37) false))
        (Tree.split
          (Tree.witness (29 / 192) false)
          (Tree.witness (-48 / 37) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (-48 / 37) false))
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.witness (-64 / 49) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-64 / 49) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-64 / 49) false)))
                (Tree.witness (29 / 192) false))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (29 / 192) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 49) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (29 / 192) false)
                    (Tree.split
                      (Tree.witness (32 / 7) true)
                      (Tree.witness (15679283 / 100000000) false)))
                  (Tree.witness (32 / 7) true)))
              (Tree.witness (32 / 7) true))
            (Tree.split
              (Tree.witness (29 / 192) false)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (32 / 7) true)))))
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 49) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-48 / 37) false))
                  (Tree.witness (32 / 7) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-64 / 49) false))
                  (Tree.witness (32 / 7) true))))
            (Tree.split
              (Tree.witness (-64 / 49) false)
              (Tree.split
                (Tree.witness (-64 / 49) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-64 / 49) false))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (32 / 7) true)
                      (Tree.split
                        (Tree.witness (7 / 48) false)
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.witness (-64 / 49) false))))))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLLLRLLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (81 / 128), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (81 / 128), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLLLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLLLRLL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) 3 = (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (5 / 8), (81 / 128), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) 3 = (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (81 / 128), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLLLRLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLLLRLRTree : Tree :=
  (Tree.witness (-64 / 49) false)

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLLLRLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLLLRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-45 / 128), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-45 / 128), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) 2 = (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-45 / 128), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) 2 = (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-45 / 128), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLLLRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 49) false)
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.witness (-5 / 8) true))
            (Tree.witness (-119 / 192) true)))
        (Tree.witness (192 / 41) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 49) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (32 / 7) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-48 / 37) false))
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.witness (-121 / 192) true))))
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.split
                  (Tree.witness (-64 / 49) false)
                  (Tree.witness (32 / 7) true))))
            (Tree.witness (192 / 41) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-119 / 192) true)
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.split
            (Tree.witness (-64 / 49) false)
            (Tree.witness (32 / 7) true))))
      (Tree.witness (-64 / 49) false)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLLLRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-45 / 128), (-11 / 32), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-45 / 128), (-11 / 32), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLLLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) 1 = (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-45 / 128), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) 1 = (⟨(-23 / 128), (-11 / 64), (-45 / 128), (-11 / 32), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) 0 = (⟨(-3 / 16), (-23 / 128), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) 0 = (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.witness (32 / 7) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.witness (-48 / 37) false)))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-64 / 49) false)
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.witness (32 / 7) true)))
                      (Tree.witness (-1638027 / 6250000) true)))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-48 / 37) false)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.witness (-64 / 49) false)))))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 49) false)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-17 / 64) true)
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.split
                            (Tree.witness (-1638027 / 6250000) true)
                            (Tree.witness (-64 / 49) false))))
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.witness (-17 / 64) true))
                  (Tree.witness (-64 / 49) false))))
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.split
        (Tree.witness (32 / 7) true)
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.witness (-48 / 37) false))
                (Tree.witness (32 / 7) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-64 / 49) false)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (32 / 7) true)
                            (Tree.witness (-48 / 37) false))
                          (Tree.witness (32 / 7) true)))
                      (Tree.witness (-13 / 48) true)))
                  (Tree.witness (-64 / 49) false))
                (Tree.witness (32 / 7) true)))
            (Tree.witness (32 / 7) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (5 / 16)⟩ : Box) 4 = (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (5 / 16)⟩ : Box) 4 = (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (5 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLRLLTree : Tree :=
  (Tree.witness (-64 / 49) false)

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLRLL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (9 / 32), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (9 / 32), (19 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-64 / 49) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-48 / 37) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 49) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-48 / 37) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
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
                  (Tree.witness (29 / 192) false)
                  (Tree.split
                    (Tree.witness (-64 / 49) false)
                    (Tree.witness (29 / 192) false)))
                (Tree.witness (29 / 192) false))))))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-48 / 37) false)))
          (Tree.witness (15679283 / 100000000) false))))
    (Tree.witness (-48 / 37) false))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLRLRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-45 / 128), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (9 / 32), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-45 / 128), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (9 / 32), (19 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.split
                  (Tree.witness (29 / 192) false)
                  (Tree.witness (32 / 7) true)))
              (Tree.witness (-48 / 37) false))
            (Tree.witness (32 / 7) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (32 / 7) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (29 / 192) false)
                  (Tree.split
                    (Tree.witness (-64 / 49) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (29 / 192) false)
                        (Tree.witness (-64 / 49) false))
                      (Tree.witness (32 / 7) true))))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (-64 / 49) false)
                    (Tree.witness (15679283 / 100000000) false)))))
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (32 / 7) true)))))))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (29 / 192) false)
              (Tree.witness (-48 / 37) false))
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-48 / 37) false)))
          (Tree.witness (15679283 / 100000000) false))))
    (Tree.witness (-48 / 37) false))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLRLRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-45 / 128), (-11 / 32), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (9 / 32), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-45 / 128), (-11 / 32), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (9 / 32), (19 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLRLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (9 / 32), (19 / 64)⟩ : Box) 1 = (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-45 / 128), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (9 / 32), (19 / 64)⟩ : Box) 1 = (⟨(-23 / 128), (-11 / 64), (-45 / 128), (-11 / 32), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (9 / 32), (19 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLRL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (9 / 32), (19 / 64)⟩ : Box) 0 = (⟨(-3 / 16), (-23 / 128), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (9 / 32), (19 / 64)⟩ : Box) 0 = (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (9 / 32), (19 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.split
        (Tree.witness (32 / 7) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 49) false)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (32 / 7) true)))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (-96 / 73) false))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLRRL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLRRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 49) false)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-48 / 37) false))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-48 / 37) false))))
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLRRRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-45 / 128), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-45 / 128), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (32 / 7) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (32 / 7) true))
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (32 / 7) true)))
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.witness (32 / 7) true)))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (32 / 7) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.split
                (Tree.witness (7 / 48) false)
                (Tree.witness (-1638027 / 6250000) true))))))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLRRRRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-45 / 128), (-11 / 32), (17 / 32), (69 / 128), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-45 / 128), (-11 / 32), (17 / 32), (69 / 128), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-64 / 49) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 49) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-64 / 49) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-64 / 49) false))
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.split
                (Tree.witness (-64 / 49) false)
                (Tree.witness (32 / 7) true)))
            (Tree.witness (-64 / 49) false))))
      (Tree.split
        (Tree.witness (-17 / 64) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (32 / 7) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (-64 / 49) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 49) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-96 / 73) false))
            (Tree.witness (-48 / 37) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 49) false)
                (Tree.split
                  (Tree.witness (-64 / 49) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-64 / 49) false))
                    (Tree.witness (32 / 7) true))))
              (Tree.split
                (Tree.witness (-64 / 49) false)
                (Tree.split
                  (Tree.witness (-64 / 49) false)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (32 / 7) true)))))
            (Tree.witness (-48 / 37) false))))
      (Tree.witness (-17 / 64) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLRRRRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLRRRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-45 / 128), (-11 / 32), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-45 / 128), (-11 / 32), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 2 = (⟨(-23 / 128), (-11 / 64), (-45 / 128), (-11 / 32), (17 / 32), (69 / 128), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-45 / 128), (-11 / 32), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 2 = (⟨(-23 / 128), (-11 / 64), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-45 / 128), (-11 / 32), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLRRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 1 = (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-45 / 128), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 1 = (⟨(-23 / 128), (-11 / 64), (-45 / 128), (-11 / 32), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLRR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 0 = (⟨(-3 / 16), (-23 / 128), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 0 = (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 4 = (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 4 = (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 3 = (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 3 = (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.witness (-48 / 37) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.witness (-53 / 192) true))
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-192 / 149) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.split
                  (Tree.witness (-64 / 49) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-13 / 48) true)
                      (Tree.witness (-64 / 49) false))
                    (Tree.witness (32 / 7) true))))
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.split
                  (Tree.witness (-64 / 49) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-13 / 48) true)
                      (Tree.witness (-48 / 37) false))
                    (Tree.split
                      (Tree.witness (32 / 7) true)
                      (Tree.witness (-48 / 37) false))))))
            (Tree.witness (-48 / 37) false)))))
    (Tree.witness (-96 / 73) false))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 2 = (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 2 = (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 1 = (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 1 = (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRLR)

public theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRL_checked : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRL

end CFM.Six.PhaseCover
