module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover5LLRRLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 21) false)
            (Tree.split
              (Tree.witness (64 / 41) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (43 / 192) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (23 / 96) false)
                      (Tree.split
                        (Tree.witness (48 / 31) false)
                        (Tree.witness (11 / 48) false)))
                    (Tree.witness (41 / 192) false)))
                (Tree.witness (96 / 61) false))))
          (Tree.witness (15 / 64) false))
        (Tree.split
          (Tree.split
            (Tree.witness (24 / 17) false)
            (Tree.split
              (Tree.witness (64 / 49) false)
              (Tree.split
                (Tree.witness (-192 / 179) false)
                (Tree.witness (192 / 137) false))))
          (Tree.witness (48 / 35) false)))
      (Tree.witness (3 / 2) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (1 / 4) false)
            (Tree.split
              (Tree.split
                (Tree.witness (43 / 192) false)
                (Tree.witness (3 / 2) false))
              (Tree.witness (7 / 32) false)))
          (Tree.witness (41 / 192) false))
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 51) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 89) false)
                (Tree.witness (32 / 25) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (7 / 32) false)
                  (Tree.witness (-115 / 192) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (41 / 192) false))
                  (Tree.witness (-60607241 / 100000000) true)))))
          (Tree.split
            (Tree.witness (96 / 71) false)
            (Tree.split
              (Tree.witness (64 / 49) false)
              (Tree.witness (41 / 192) false)))))
      (Tree.witness (192 / 145) false)))

private theorem cover5LLRRLLRLRL : Exterior false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 0 cover5LLRRLLRLRLTree (by decide +kernel)

private def cover5LLRRLLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 41) false)
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 41) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (48 / 31) false)
                      (Tree.split
                        (Tree.witness (11 / 48) false)
                        (Tree.witness (96 / 61) false)))
                    (Tree.split
                      (Tree.witness (96 / 59) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (64 / 39) false)
                          (Tree.witness (-192 / 175) false))
                        (Tree.witness (64 / 39) false))))
                  (Tree.split
                    (Tree.witness (5 / 24) false)
                    (Tree.split
                      (Tree.witness (48 / 31) false)
                      (Tree.witness (41 / 192) false)))))
              (Tree.witness (8 / 5) false)))
          (Tree.witness (192 / 119) false))
        (Tree.split
          (Tree.witness (64 / 45) false)
          (Tree.witness (64 / 45) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 43) false)
              (Tree.witness (96 / 67) false))
            (Tree.split
              (Tree.witness (-192 / 173) false)
              (Tree.split
                (Tree.witness (64 / 43) false)
                (Tree.witness (-192 / 175) false))))
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (64 / 41) false))
            (Tree.split
              (Tree.witness (-192 / 83) true)
              (Tree.split
                (Tree.witness (192 / 119) false)
                (Tree.witness (-64 / 55) false)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 67) false)
                (Tree.witness (-48 / 43) false))
              (Tree.witness (192 / 131) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 83) false)
                  (Tree.witness (3 / 16) false))
                (Tree.witness (-192 / 173) false))
              (Tree.witness (24 / 17) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-12 / 5) true)
              (Tree.witness (64 / 43) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-64 / 27) true)
                      (Tree.witness (-192 / 161) false))
                    (Tree.witness (-50000000 / 18699419) true))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-50000000 / 18699419) true)
                        (Tree.witness (96 / 65) false))
                      (Tree.witness (35 / 192) false))
                    (Tree.witness (-50000000 / 18699419) true)))
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.split
                (Tree.witness (3 / 2) false)
                (Tree.witness (-192 / 157) false)))))))
    (Tree.split
      (Tree.witness (8 / 5) false)
      (Tree.split
        (Tree.witness (192 / 127) false)
        (Tree.witness (192 / 131) false))))

private theorem cover5LLRRLLRLRRL : Exterior false true false (⟨(-1), (-3 / 4), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1), (-3 / 4), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 1 cover5LLRRLLRLRRLTree (by decide +kernel)

private def cover5LLRRLLRLRRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (41 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.witness (43 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (41 / 192) false)
                  (Tree.witness (-32 / 29) false))
                (Tree.split
                  (Tree.witness (48 / 29) false)
                  (Tree.witness (-64 / 57) false)))
              (Tree.split
                (Tree.witness (5 / 24) false)
                (Tree.split
                  (Tree.witness (5 / 24) false)
                  (Tree.witness (-96 / 85) false)))))
          (Tree.witness (19 / 96) false)))
      (Tree.split
        (Tree.witness (96 / 61) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 61) false)
              (Tree.split
                (Tree.witness (7 / 32) false)
                (Tree.witness (192 / 121) false)))
            (Tree.split
              (Tree.witness (48 / 29) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (48 / 29) false)
                  (Tree.witness (-96 / 83) false))
                (Tree.witness (64 / 39) false))))
          (Tree.witness (64 / 43) false))))
    (Tree.split
      (Tree.witness (13 / 64) false)
      (Tree.split
        (Tree.witness (5 / 24) false)
        (Tree.split
          (Tree.split
            (Tree.witness (7 / 32) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (13 / 64) false)
                  (Tree.split
                    (Tree.witness (-8 / 7) false)
                    (Tree.witness (37 / 192) false)))
                (Tree.witness (48 / 31) false))
              (Tree.witness (41 / 192) false)))
          (Tree.witness (37 / 192) false)))))

private theorem cover5LLRRLLRLRRRLLLL : Exterior false true false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4)⟩ : Box) 0 cover5LLRRLLRLRRRLLLLTree (by decide +kernel)

private def cover5LLRRLLRLRRRLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (24 / 13) false)
        (Tree.witness (-13 / 96) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 35) false)
                (Tree.witness (-192 / 167) false))
              (Tree.witness (16 / 9) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (16 / 9) false)
                  (Tree.witness (13 / 64) false))
                (Tree.witness (-192 / 167) false))
              (Tree.split
                (Tree.witness (192 / 107) false)
                (Tree.witness (-48 / 41) false))))
          (Tree.witness (192 / 103) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-9 / 64) true)
                (Tree.split
                  (Tree.witness (-64 / 55) false)
                  (Tree.witness (-9 / 64) true)))
              (Tree.witness (64 / 39) false))
            (Tree.witness (19 / 96) false))
          (Tree.witness (12 / 7) false))))
    (Tree.witness (64 / 39) false))

private theorem cover5LLRRLLRLRRRLLLRL : Exterior false true false (⟨(-3 / 4), (-5 / 8), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (-1 / 4), (0)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 4), (-5 / 8), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (-1 / 4), (0)⟩ : Box) 1 cover5LLRRLLRLRRRLLLRLTree (by decide +kernel)

private def cover5LLRRLLRLRRRLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (13 / 64) false)
          (Tree.witness (192 / 101) false))
        (Tree.witness (-7 / 48) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (13 / 64) false)
                (Tree.witness (-64 / 55) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 55) false)
                  (Tree.witness (37 / 192) false))
                (Tree.witness (-192 / 161) false)))
            (Tree.witness (5 / 24) false))
          (Tree.split
            (Tree.witness (96 / 55) false)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 109) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 161) false)
                      (Tree.witness (19 / 96) false))
                    (Tree.witness (192 / 103) false))
                  (Tree.split
                    (Tree.witness (3 / 16) false)
                    (Tree.witness (-17 / 96) true))))
              (Tree.split
                (Tree.witness (32 / 5) true)
                (Tree.split
                  (Tree.witness (32 / 5) true)
                  (Tree.split
                    (Tree.witness (19 / 96) false)
                    (Tree.witness (192 / 103) false)))))))
        (Tree.split
          (Tree.witness (35 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1 / 6) true)
              (Tree.witness (32 / 19) false))
            (Tree.witness (3 / 16) false)))))
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 23) true)
        (Tree.split
          (Tree.witness (37 / 192) false)
          (Tree.witness (48 / 7) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (16 / 9) false)
                (Tree.split
                  (Tree.witness (32 / 19) false)
                  (Tree.split
                    (Tree.witness (13 / 64) false)
                    (Tree.witness (16 / 9) false))))
              (Tree.witness (64 / 37) false))
            (Tree.split
              (Tree.split
                (Tree.witness (5 / 24) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (5 / 24) false)
                    (Tree.witness (96 / 13) true))
                  (Tree.witness (37 / 192) false)))
              (Tree.split
                (Tree.witness (192 / 23) true)
                (Tree.split
                  (Tree.witness (192 / 23) true)
                  (Tree.split
                    (Tree.witness (19 / 96) false)
                    (Tree.witness (192 / 25) true))))))
          (Tree.witness (48 / 7) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (37 / 192) false)
              (Tree.witness (96 / 59) false))
            (Tree.witness (3 / 16) false))
          (Tree.witness (64 / 39) false)))))

private theorem cover5LLRRLLRLRRRLLLRR : Exterior false true false (⟨(-5 / 8), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (-1 / 4), (0)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 8), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (-1 / 4), (0)⟩ : Box) 1 cover5LLRRLLRLRRRLLLRRTree (by decide +kernel)


private theorem cover5LLRRLLRLRRRLLLR : Exterior false true false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (-1 / 4), (0)⟩ : Box) := by
  have hl : left (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (-1 / 4), (0)⟩ : Box) 0 = (⟨(-3 / 4), (-5 / 8), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (-1 / 4), (0)⟩ : Box) 0 = (⟨(-5 / 8), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (-1 / 4), (0)⟩ : Box) 0 (hl.symm ▸ cover5LLRRLLRLRRRLLLRL) (hr.symm ▸ cover5LLRRLLRLRRRLLLRR)


private theorem cover5LLRRLLRLRRRLLL : Exterior false true false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (-1 / 2), (0)⟩ : Box) 4 = (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (-1 / 2), (0)⟩ : Box) 4 = (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (-1 / 2), (0)⟩ : Box) 4 (hl.symm ▸ cover5LLRRLLRLRRRLLLL) (hr.symm ▸ cover5LLRRLLRLRRRLLLR)

private def cover5LLRRLLRLRRRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (37 / 192) false)
    (Tree.split
      (Tree.split
        (Tree.witness (-25 / 192) true)
        (Tree.witness (64 / 43) false))
      (Tree.split
        (Tree.witness (-9 / 64) true)
        (Tree.split
          (Tree.witness (35 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (11 / 64) false)
              (Tree.split
                (Tree.witness (48 / 29) false)
                (Tree.witness (11 / 64) false)))
            (Tree.witness (31 / 192) false))))))

private theorem cover5LLRRLLRLRRRLLR : Exterior false true false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (3 / 4), (1), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (3 / 4), (1), (-1 / 2), (0)⟩ : Box) 4 cover5LLRRLLRLRRRLLRTree (by decide +kernel)


private theorem cover5LLRRLLRLRRRLL : Exterior false true false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 3 = (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 3 = (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (3 / 4), (1), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 3 (hl.symm ▸ cover5LLRRLLRLRRRLLL) (hr.symm ▸ cover5LLRRLLRLRRRLLR)

private def cover5LLRRLLRLRRRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-64 / 57) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 85) false)
          (Tree.split
            (Tree.witness (64 / 47) false)
            (Tree.witness (-48 / 41) false)))
        (Tree.witness (-32 / 29) false)))
    (Tree.split
      (Tree.witness (-192 / 169) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 83) false)
          (Tree.split
            (Tree.witness (5 / 24) false)
            (Tree.split
              (Tree.split
                (Tree.witness (13 / 64) false)
                (Tree.split
                  (Tree.witness (13 / 64) false)
                  (Tree.witness (-96 / 85) false)))
              (Tree.witness (19 / 96) false))))
        (Tree.witness (-48 / 43) false))))

private theorem cover5LLRRLLRLRRRLRLL : Exterior false true false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4)⟩ : Box) 0 cover5LLRRLLRLRRRLRLLTree (by decide +kernel)

private def cover5LLRRLLRLRRRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-64 / 53) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 41) false)
            (Tree.witness (16 / 9) false))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 127) false)
              (Tree.witness (-96 / 79) false))
            (Tree.witness (48 / 29) false)))
        (Tree.witness (-64 / 55) false)))
    (Tree.split
      (Tree.witness (-16 / 13) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-6 / 5) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 53) false)
                (Tree.witness (96 / 55) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 29) true)
                    (Tree.split
                      (Tree.witness (-32 / 27) false)
                      (Tree.witness (192 / 31) true)))
                  (Tree.witness (-48 / 41) false))
                (Tree.split
                  (Tree.witness (64 / 9) true)
                  (Tree.witness (-32 / 27) false)))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-32 / 27) false)
                (Tree.split
                  (Tree.witness (192 / 127) false)
                  (Tree.witness (-64 / 55) false)))
              (Tree.split
                (Tree.witness (-6 / 5) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (3 / 16) false)
                      (Tree.split
                        (Tree.witness (-64 / 53) false)
                        (Tree.witness (3 / 16) false)))
                    (Tree.witness (17 / 96) false))
                  (Tree.witness (-48 / 41) false))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (48 / 29) false)
                  (Tree.witness (-50000000 / 38852541) false))
                (Tree.witness (96 / 59) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-64 / 53) false)
                      (Tree.witness (192 / 109) false))
                    (Tree.split
                      (Tree.witness (17 / 96) false)
                      (Tree.witness (32 / 19) false)))
                  (Tree.witness (-50000000 / 38852541) false))
                (Tree.split
                  (Tree.witness (96 / 59) false)
                  (Tree.witness (-50000000 / 38852541) false))))))
        (Tree.witness (-50000000 / 38852541) false))))

private theorem cover5LLRRLLRLRRRLRLR : Exterior false true false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 4), (0)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 4), (0)⟩ : Box) 0 cover5LLRRLLRLRRRLRLRTree (by decide +kernel)


private theorem cover5LLRRLLRLRRRLRL : Exterior false true false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 2), (0)⟩ : Box) 4 = (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 2), (0)⟩ : Box) 4 = (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 2), (0)⟩ : Box) 4 (hl.symm ▸ cover5LLRRLLRLRRRLRLL) (hr.symm ▸ cover5LLRRLLRLRRRLRLR)

private def cover5LLRRLLRLRRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (37 / 192) false)
          (Tree.witness (-48 / 43) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (13 / 64) false)
              (Tree.split
                (Tree.witness (192 / 131) false)
                (Tree.witness (19 / 96) false)))
            (Tree.witness (3 / 16) false))
          (Tree.witness (-192 / 167) false)))
      (Tree.split
        (Tree.witness (37 / 192) false)
        (Tree.split
          (Tree.witness (3 / 16) false)
          (Tree.split
            (Tree.witness (-192 / 169) false)
            (Tree.witness (3 / 16) false)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 161) false)
              (Tree.split
                (Tree.witness (-192 / 77) true)
                (Tree.split
                  (Tree.witness (-5 / 32) true)
                  (Tree.split
                    (Tree.witness (-29 / 192) true)
                    (Tree.witness (-50000000 / 38852541) false)))))
            (Tree.split
              (Tree.witness (11 / 64) false)
              (Tree.witness (-31 / 192) true)))
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 65) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (35 / 192) false)
                    (Tree.witness (-64 / 55) false))
                  (Tree.witness (3 / 2) false)))
              (Tree.witness (192 / 127) false))
            (Tree.split
              (Tree.witness (48 / 35) false)
              (Tree.witness (64 / 45) false)))
          (Tree.witness (-64 / 53) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (11 / 64) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-31 / 192) true)
                  (Tree.split
                    (Tree.witness (-5 / 32) true)
                    (Tree.witness (-50000000 / 38852541) false)))
                (Tree.witness (11 / 64) false)))
            (Tree.witness (31 / 192) false))
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (19 / 96) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (48 / 31) false)
                      (Tree.witness (11 / 64) false))
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.witness (32 / 21) false))
                (Tree.split
                  (Tree.witness (35 / 192) false)
                  (Tree.split
                    (Tree.witness (35 / 192) false)
                    (Tree.witness (-50000000 / 38852541) false)))))
            (Tree.witness (35 / 192) false))
          (Tree.witness (-50000000 / 38852541) false)))))

private theorem cover5LLRRLLRLRRRLRR : Exterior false true false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (3 / 4), (1), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (3 / 4), (1), (-1 / 2), (0)⟩ : Box) 4 cover5LLRRLLRLRRRLRRTree (by decide +kernel)


private theorem cover5LLRRLLRLRRRLR : Exterior false true false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 3 = (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 3 = (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (3 / 4), (1), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 3 (hl.symm ▸ cover5LLRRLLRLRRRLRL) (hr.symm ▸ cover5LLRRLLRLRRRLRR)


private theorem cover5LLRRLLRLRRRL : Exterior false true false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 2 = (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 2 = (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 2 (hl.symm ▸ cover5LLRRLLRLRRRLL) (hr.symm ▸ cover5LLRRLLRLRRRLR)

private def cover5LLRRLLRLRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (8 / 5) false)
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 61) false)
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 43) false)
                (Tree.witness (192 / 127) false))
              (Tree.witness (3 / 2) false)))
          (Tree.witness (96 / 61) false)))
      (Tree.witness (8 / 5) false))
    (Tree.split
      (Tree.witness (16 / 11) false)
      (Tree.witness (64 / 43) false)))

private theorem cover5LLRRLLRLRRRRL : Exterior false true false (⟨(-3 / 4), (-1 / 2), (-1 / 4), (0), (0), (1 / 4), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 4), (-1 / 2), (-1 / 4), (0), (0), (1 / 4), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 3 cover5LLRRLLRLRRRRLTree (by decide +kernel)

private def cover5LLRRLLRLRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 21) false)
            (Tree.witness (-8 / 7) false))
          (Tree.witness (32 / 21) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (64 / 41) false)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (64 / 43) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (19 / 96) false)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-60607241 / 100000000) true)))))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-121 / 192) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 119) false)
            (Tree.witness (-96 / 79) false))
          (Tree.witness (96 / 61) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 61) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (64 / 9) true)
                      (Tree.witness (-48 / 41) false))
                    (Tree.witness (96 / 13) true)))
                (Tree.witness (64 / 9) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 125) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (3 / 2) false)
                      (Tree.witness (-6 / 5) false))
                    (Tree.witness (192 / 127) false)))
                (Tree.witness (8 / 5) false)))
            (Tree.witness (-192 / 157) false))
          (Tree.split
            (Tree.witness (96 / 61) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (96 / 13) true))
              (Tree.witness (16 / 11) false))))))
    (Tree.split
      (Tree.witness (192 / 149) false)
      (Tree.split
        (Tree.witness (192 / 133) false)
        (Tree.split
          (Tree.split
            (Tree.witness (24 / 17) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 157) false)
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 137) false)
                  (Tree.split
                    (Tree.witness (3 / 16) false)
                    (Tree.witness (192 / 137) false)))
                (Tree.split
                  (Tree.witness (24 / 17) false)
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (64 / 45) false))))))
          (Tree.witness (192 / 133) false)))))

private theorem cover5LLRRLLRLRRRRR : Exterior false true false (⟨(-3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 3 cover5LLRRLLRLRRRRRTree (by decide +kernel)


private theorem cover5LLRRLLRLRRRR : Exterior false true false (⟨(-3 / 4), (-1 / 2), (-1 / 4), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-3 / 4), (-1 / 2), (-1 / 4), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 2 = (⟨(-3 / 4), (-1 / 2), (-1 / 4), (0), (0), (1 / 4), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 4), (-1 / 2), (-1 / 4), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 2 = (⟨(-3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 4), (-1 / 2), (-1 / 4), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 2 (hl.symm ▸ cover5LLRRLLRLRRRRL) (hr.symm ▸ cover5LLRRLLRLRRRRR)


private theorem cover5LLRRLLRLRRR : Exterior false true false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-3 / 4), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 1 = (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 4), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 1 = (⟨(-3 / 4), (-1 / 2), (-1 / 4), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 1 (hl.symm ▸ cover5LLRRLLRLRRRL) (hr.symm ▸ cover5LLRRLLRLRRRR)


private theorem cover5LLRRLLRLRR : Exterior false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 0 = (⟨(-1), (-3 / 4), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 0 = (⟨(-3 / 4), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 0 (hl.symm ▸ cover5LLRRLLRLRRL) (hr.symm ▸ cover5LLRRLLRLRRR)


private theorem cover5LLRRLLRLR : Exterior false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover5LLRRLLRLRL) (hr.symm ▸ cover5LLRRLLRLRR)

public theorem cover5LLRRLLRLR_checked : Exterior false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) := cover5LLRRLLRLR
private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLRTree : Tree :=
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
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-50000000 / 38852541) false))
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
            (Tree.witness (25000000 / 5300587) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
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
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-50000000 / 38852541) false)
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.witness (-60607241 / 100000000) true))))
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) 2 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLRTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLR_checked : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) := cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-50000000 / 38852541) false)
    (Tree.split
      (Tree.split
        Tree.localLeaf
        (Tree.witness (-50000000 / 38852541) false))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRLL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (1 / 4), (65 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (1 / 4), (65 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          Tree.localLeaf
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (-50000000 / 38852541) false))
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.witness (-50000000 / 38852541) false)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRLRL : Exterior false true false (⟨(-47 / 256), (-93 / 512), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-93 / 512), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      Tree.localLeaf
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
      Tree.localLeaf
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
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.split
                          Tree.localLeaf
                          (Tree.witness (25000000 / 5300587) true))))))
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.witness (25000000 / 5300587) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRLRRLL : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (-50000000 / 18699419) true))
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
                      (Tree.witness (-50000000 / 18699419) true))
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-50000000 / 18699419) true))
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-50000000 / 38852541) false))))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-50000000 / 18699419) true))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-50000000 / 38852541) false))))))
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
            (Tree.witness (-50000000 / 18699419) true))
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (-50000000 / 38852541) false))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRLRRLR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRLRRL : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) 2 = (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) 2 = (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRLRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRLRRRTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (25000000 / 5300587) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRLRRR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRLRR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) 1 = (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) 1 = (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRLR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) 0 = (⟨(-47 / 256), (-93 / 512), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) 0 = (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (1 / 4), (33 / 128)⟩ : Box) 4 = (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (1 / 4), (33 / 128)⟩ : Box) 4 = (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (1 / 4), (33 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRLTree : Tree :=
  (Tree.witness (-50000000 / 38852541) false)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (1 / 4), (65 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (1 / 4), (65 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          Tree.localLeaf
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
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

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRL : Exterior false true false (⟨(-47 / 256), (-93 / 512), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-93 / 512), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLLLTree : Tree :=
  (Tree.split
    Tree.localLeaf
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (25000000 / 5300587) true)))))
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
                      (Tree.split
                        Tree.localLeaf
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (-50000000 / 38852541) false)))))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.split
                        Tree.localLeaf
                        (Tree.witness (25000000 / 5300587) true))))
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-50000000 / 38852541) false))
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        Tree.localLeaf
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.split
                        Tree.localLeaf
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-50000000 / 38852541) false))))
              (Tree.witness (-1638027 / 6250000) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLLL : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (65 / 256), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (65 / 256), (33 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLLRLLTree : Tree :=
  (Tree.witness (-50000000 / 38852541) false)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLLRLL : Exterior false true false (⟨(-93 / 512), (-185 / 1024), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-185 / 1024), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-50000000 / 38852541) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-192 / 149) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-50000000 / 38852541) false)
                            (Tree.witness (25000000 / 5300587) true))
                          (Tree.witness (-50000000 / 38852541) false))
                        (Tree.witness (-50000000 / 38852541) false)))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (-50000000 / 38852541) false))
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.split
                              (Tree.witness (-50000000 / 38852541) false)
                              (Tree.split
                                (Tree.split
                                  (Tree.witness (-1638027 / 6250000) true)
                                  (Tree.witness (-50000000 / 38852541) false))
                                (Tree.split
                                  (Tree.witness (25000000 / 5300587) true)
                                  (Tree.witness (-50000000 / 38852541) false))))
                            (Tree.witness (-1638027 / 6250000) true))
                          (Tree.split
                            (Tree.witness (-192 / 149) false)
                            (Tree.witness (-1638027 / 6250000) true)))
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
                            (Tree.witness (15679283 / 100000000) false)
                            (Tree.witness (-1638027 / 6250000) true))
                          (Tree.witness (15679283 / 100000000) false))
                        (Tree.witness (-50000000 / 38852541) false))))
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-50000000 / 38852541) false))))))
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-50000000 / 38852541) false))))))
    (Tree.witness (-50000000 / 38852541) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLLRLRL : Exterior false true false (⟨(-185 / 1024), (-23 / 128), (-99 / 256), (-395 / 1024), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-185 / 1024), (-23 / 128), (-99 / 256), (-395 / 1024), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLLRLRRLLLTree : Tree :=
  (Tree.witness (-50000000 / 38852541) false)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLLRLRRLLL : Exterior false true false (⟨(-185 / 1024), (-23 / 128), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (65 / 256), (261 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-185 / 1024), (-23 / 128), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (65 / 256), (261 / 1024)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLLRLRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLLRLRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true)))))
      (Tree.witness (-50000000 / 38852541) false))
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.witness (-50000000 / 38852541) false)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLLRLRRLLRL : Exterior false true false (⟨(-185 / 1024), (-369 / 2048), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-185 / 1024), (-369 / 2048), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLLRLRRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLLRLRRLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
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
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-192 / 149) false))))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (25000000 / 5300587) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-50000000 / 38852541) false))))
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
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (-192 / 149) false)
                      (Tree.witness (25000000 / 5300587) true)))
                  (Tree.witness (25000000 / 5300587) true))))))))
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
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (-192 / 149) false))
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-50000000 / 38852541) false)))))
      (Tree.witness (-50000000 / 38852541) false)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLLRLRRLLRRL : Exterior false true false (⟨(-369 / 2048), (-23 / 128), (-395 / 1024), (-789 / 2048), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-369 / 2048), (-23 / 128), (-395 / 1024), (-789 / 2048), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLLRLRRLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLLRLRRLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.witness (25000000 / 5300587) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (-192 / 149) false)
            (Tree.witness (25000000 / 5300587) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLLRLRRLLRRR : Exterior false true false (⟨(-369 / 2048), (-23 / 128), (-789 / 2048), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-369 / 2048), (-23 / 128), (-789 / 2048), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLLRLRRLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLLRLRRLLRR : Exterior false true false (⟨(-369 / 2048), (-23 / 128), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) := by
  have hl : left (⟨(-369 / 2048), (-23 / 128), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) 1 = (⟨(-369 / 2048), (-23 / 128), (-395 / 1024), (-789 / 2048), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-369 / 2048), (-23 / 128), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) 1 = (⟨(-369 / 2048), (-23 / 128), (-789 / 2048), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-369 / 2048), (-23 / 128), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLLRLRRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLLRLRRLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLLRLRRLLR : Exterior false true false (⟨(-185 / 1024), (-23 / 128), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) := by
  have hl : left (⟨(-185 / 1024), (-23 / 128), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) 0 = (⟨(-185 / 1024), (-369 / 2048), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-185 / 1024), (-23 / 128), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) 0 = (⟨(-369 / 2048), (-23 / 128), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-185 / 1024), (-23 / 128), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLLRLRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLLRLRRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLLRLRRLL : Exterior false true false (⟨(-185 / 1024), (-23 / 128), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (65 / 256), (131 / 512)⟩ : Box) := by
  have hl : left (⟨(-185 / 1024), (-23 / 128), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (65 / 256), (131 / 512)⟩ : Box) 4 = (⟨(-185 / 1024), (-23 / 128), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (65 / 256), (261 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-185 / 1024), (-23 / 128), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (65 / 256), (131 / 512)⟩ : Box) 4 = (⟨(-185 / 1024), (-23 / 128), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-185 / 1024), (-23 / 128), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (65 / 256), (131 / 512)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLLRLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLLRLRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLLRLRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-50000000 / 38852541) false)
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 149) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.witness (-50000000 / 38852541) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-50000000 / 38852541) false)))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-50000000 / 38852541) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-1638027 / 6250000) true)))))))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-50000000 / 38852541) false)))
                (Tree.witness (15679283 / 100000000) false))))
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (25000000 / 5300587) true)))))
          (Tree.witness (-50000000 / 38852541) false)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLLRLRRLR : Exterior false true false (⟨(-185 / 1024), (-23 / 128), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (591 / 1024), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-185 / 1024), (-23 / 128), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (591 / 1024), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLLRLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLLRLRRL : Exterior false true false (⟨(-185 / 1024), (-23 / 128), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) := by
  have hl : left (⟨(-185 / 1024), (-23 / 128), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) 3 = (⟨(-185 / 1024), (-23 / 128), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (65 / 256), (131 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-185 / 1024), (-23 / 128), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) 3 = (⟨(-185 / 1024), (-23 / 128), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (591 / 1024), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-185 / 1024), (-23 / 128), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLLRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLLRLRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLLRLRRRTree : Tree :=
  (Tree.witness (-50000000 / 38852541) false)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLLRLRRR : Exterior false true false (⟨(-185 / 1024), (-23 / 128), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-185 / 1024), (-23 / 128), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLLRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLLRLRR : Exterior false true false (⟨(-185 / 1024), (-23 / 128), (-395 / 1024), (-197 / 512), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) := by
  have hl : left (⟨(-185 / 1024), (-23 / 128), (-395 / 1024), (-197 / 512), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) 2 = (⟨(-185 / 1024), (-23 / 128), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-185 / 1024), (-23 / 128), (-395 / 1024), (-197 / 512), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) 2 = (⟨(-185 / 1024), (-23 / 128), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-185 / 1024), (-23 / 128), (-395 / 1024), (-197 / 512), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLLRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLLRLR : Exterior false true false (⟨(-185 / 1024), (-23 / 128), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) := by
  have hl : left (⟨(-185 / 1024), (-23 / 128), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) 1 = (⟨(-185 / 1024), (-23 / 128), (-99 / 256), (-395 / 1024), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-185 / 1024), (-23 / 128), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) 1 = (⟨(-185 / 1024), (-23 / 128), (-395 / 1024), (-197 / 512), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-185 / 1024), (-23 / 128), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLLRL : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) := by
  have hl : left (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) 0 = (⟨(-93 / 512), (-185 / 1024), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) 0 = (⟨(-185 / 1024), (-23 / 128), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLLRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (-50000000 / 38852541) false))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLLRRL : Exterior false true false (⟨(-93 / 512), (-185 / 1024), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-185 / 1024), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLLRRRLTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLLRRRL : Exterior false true false (⟨(-185 / 1024), (-23 / 128), (-99 / 256), (-395 / 1024), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-185 / 1024), (-23 / 128), (-99 / 256), (-395 / 1024), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLLRRRRLTree : Tree :=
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
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (25000000 / 5300587) true)))))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-192 / 149) false))
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-50000000 / 38852541) false))
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-50000000 / 38852541) false))))
                (Tree.witness (-1638027 / 6250000) true))))))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLLRRRRL : Exterior false true false (⟨(-185 / 1024), (-23 / 128), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-185 / 1024), (-23 / 128), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLLRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLLRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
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
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (25000000 / 5300587) true)))))
            (Tree.witness (-50000000 / 38852541) false))))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-192 / 149) false))
            (Tree.witness (-50000000 / 38852541) false))))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLLRRRRR : Exterior false true false (⟨(-185 / 1024), (-23 / 128), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-185 / 1024), (-23 / 128), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLLRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLLRRRR : Exterior false true false (⟨(-185 / 1024), (-23 / 128), (-395 / 1024), (-197 / 512), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-185 / 1024), (-23 / 128), (-395 / 1024), (-197 / 512), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 2 = (⟨(-185 / 1024), (-23 / 128), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-185 / 1024), (-23 / 128), (-395 / 1024), (-197 / 512), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 2 = (⟨(-185 / 1024), (-23 / 128), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-185 / 1024), (-23 / 128), (-395 / 1024), (-197 / 512), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLLRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLLRRR : Exterior false true false (⟨(-185 / 1024), (-23 / 128), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-185 / 1024), (-23 / 128), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 1 = (⟨(-185 / 1024), (-23 / 128), (-99 / 256), (-395 / 1024), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-185 / 1024), (-23 / 128), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 1 = (⟨(-185 / 1024), (-23 / 128), (-395 / 1024), (-197 / 512), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-185 / 1024), (-23 / 128), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLLRR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 0 = (⟨(-93 / 512), (-185 / 1024), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 0 = (⟨(-185 / 1024), (-23 / 128), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLLR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 4 = (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 4 = (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLL : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 3 = (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 3 = (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLRTree : Tree :=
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
              (Tree.witness (-192 / 149) false))
            (Tree.witness (-50000000 / 18699419) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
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
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.witness (-192 / 149) false))
                      (Tree.witness (-50000000 / 38852541) false))))))
            (Tree.witness (-50000000 / 38852541) false)))))
    (Tree.witness (-50000000 / 38852541) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRL : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 2 = (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 2 = (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRRLLTree : Tree :=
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
            (Tree.witness (-50000000 / 38852541) false)))
        (Tree.witness (25000000 / 5300587) true)))
    (Tree.witness (25000000 / 5300587) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRRLL : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (65 / 256), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (65 / 256), (33 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-192 / 149) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-50000000 / 38852541) false))
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-192 / 149) false))
                  (Tree.witness (25000000 / 5300587) true)))))
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-50000000 / 38852541) false))))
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
                  (Tree.witness (25000000 / 5300587) true))))))
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRRLR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRRL : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 3 = (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 3 = (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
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
            (Tree.witness (-50000000 / 38852541) false)))))
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (-192 / 149) false)
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (-50000000 / 38852541) false))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRRR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 2 = (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 2 = (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 1 = (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 1 = (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 0 = (⟨(-47 / 256), (-93 / 512), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 0 = (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) 4 = (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) 4 = (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) 3 = (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) 3 = (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRRR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRR_checked : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRR
private def cover5LLRRRRRRRLRLLRRLRLLRRRRRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-4 / 3) false)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 143) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-4 / 3) false))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.witness (-64 / 47) false)
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRRLLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 2 cover5LLRRRRRRRLRLLRRLRLLRRRRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRLRLLRRRRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 71) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-96 / 71) false)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.witness (48 / 11) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25 / 192) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (13 / 96) false)
                      (Tree.witness (-96 / 71) false)))
                  (Tree.witness (25 / 192) false))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (1 / 8) false)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.witness (48 / 11) true)
            (Tree.split
              (Tree.witness (48 / 11) true)
              (Tree.split
                (Tree.witness (25 / 192) false)
                (Tree.witness (48 / 11) true))))))
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (48 / 11) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 11) true)
              (Tree.witness (-25 / 96) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 47) false)
                (Tree.witness (64 / 15) true))
              (Tree.split
                (Tree.witness (25 / 192) false)
                (Tree.witness (-1638027 / 6250000) true)))))
        (Tree.witness (13 / 96) false))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRRLLRL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-9 / 32), (-1 / 4), (9 / 16), (19 / 32), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-9 / 32), (-1 / 4), (9 / 16), (19 / 32), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLRRLRLLRRRRRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRLRLLRRRRRLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-96 / 71) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 143) false)
              (Tree.split
                (Tree.witness (-96 / 71) false)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (64 / 15) true)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.witness (-96 / 71) false)))))
            (Tree.split
              (Tree.witness (13 / 96) false)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-96 / 71) false))))))
          (Tree.witness (-4 / 3) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 47) false)
              (Tree.witness (64 / 15) true))
            (Tree.split
              (Tree.witness (-96 / 71) false)
              (Tree.split
                (Tree.witness (-64 / 47) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (64 / 15) true)
                      (Tree.witness (25 / 192) false))
                    (Tree.witness (-96 / 71) false))
                  (Tree.witness (64 / 15) true)))))
          (Tree.witness (-192 / 143) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (48 / 11) true)
          (Tree.witness (-64 / 47) false)))
      (Tree.split
        (Tree.witness (-9 / 32) true)
        (Tree.split
          (Tree.witness (64 / 15) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 71) false)
                (Tree.split
                  (Tree.witness (-64 / 47) false)
                  (Tree.witness (48 / 11) true)))
              (Tree.witness (64 / 15) true))
            (Tree.split
              (Tree.witness (-64 / 47) false)
              (Tree.witness (-9 / 32) true)))))))

private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRRLLRRL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (13 / 16), (27 / 32), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (13 / 16), (27 / 32), (3 / 8), (7 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLRRLRLLRRRRRLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRLRLLRRRRRLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-192 / 143) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 8) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (1 / 8) false))
          (Tree.witness (-4 / 3) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25 / 192) false)
              (Tree.split
                (Tree.witness (-64 / 47) false)
                (Tree.witness (25 / 192) false)))
            (Tree.witness (25 / 192) false))
          (Tree.witness (-192 / 143) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (-96 / 71) false)))
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (64 / 15) true)))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 47) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-64 / 47) false)
              (Tree.witness (-1638027 / 6250000) true)))))))

private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRRLLRRR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (27 / 32), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (27 / 32), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLRRLRLLRRRRRLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRRLLRR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 3 = (⟨(-3 / 16), (-5 / 32), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (13 / 16), (27 / 32), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 3 = (⟨(-3 / 16), (-5 / 32), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (27 / 32), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRRLLRRR)


private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRRLLR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-9 / 32), (-1 / 4), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-9 / 32), (-1 / 4), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 2 = (⟨(-3 / 16), (-5 / 32), (-9 / 32), (-1 / 4), (9 / 16), (19 / 32), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-9 / 32), (-1 / 4), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 2 = (⟨(-3 / 16), (-5 / 32), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-9 / 32), (-1 / 4), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRRLLRR)


private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRRLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 1 = (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 1 = (⟨(-3 / 16), (-5 / 32), (-9 / 32), (-1 / 4), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRRLLR)

private def cover5LLRRRRRRRLRLLRRLRLLRRRRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (1 / 8) false)
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (13 / 96) false)
              (Tree.witness (-64 / 47) false)))
          (Tree.witness (23 / 192) false))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.witness (23 / 192) false)
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRRLRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 2 cover5LLRRRRRRRLRLLRRLRLLRRRRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRLRLLRRRRRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (25 / 192) false)
          (Tree.split
            (Tree.witness (1 / 8) false)
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 8) false)
                (Tree.witness (48 / 11) true))
              (Tree.witness (1 / 8) false))))
        (Tree.witness (23 / 192) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (64 / 15) true))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (25 / 192) false)
            (Tree.split
              (Tree.witness (64 / 15) true)
              (Tree.witness (1 / 8) false))))))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.witness (23 / 192) false))))

private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRRLRRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (9 / 16), (19 / 32), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (9 / 16), (19 / 32), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLRRLRLLRRRRRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRLRLLRRRRRLRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (1 / 8) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (13 / 96) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25 / 192) false)
                      (Tree.witness (-13 / 48) true))
                    (Tree.witness (25 / 192) false))))
              (Tree.witness (1 / 8) false)))
          (Tree.witness (1 / 8) false))
        (Tree.split
          (Tree.split
            (Tree.witness (13 / 96) false)
            (Tree.split
              (Tree.witness (-96 / 71) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (25 / 192) false)
                  (Tree.witness (-192 / 143) false))
                (Tree.split
                  (Tree.witness (25 / 192) false)
                  (Tree.witness (-192 / 143) false)))))
          (Tree.witness (-64 / 47) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 15) true)
                  (Tree.split
                    (Tree.witness (64 / 15) true)
                    (Tree.split
                      (Tree.witness (25 / 192) false)
                      (Tree.witness (64 / 15) true))))
                (Tree.witness (48 / 11) true))
              (Tree.witness (13 / 96) false)))
          (Tree.witness (25 / 192) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-43 / 64) true)
            (Tree.split
              (Tree.witness (-64 / 47) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-65 / 96) true)
                      (Tree.split
                        (Tree.witness (-64 / 47) false)
                        (Tree.witness (-2 / 3) true)))
                    (Tree.witness (1 / 8) false))
                  (Tree.witness (-43 / 64) true))
                (Tree.witness (-43 / 64) true))))
          (Tree.split
            (Tree.witness (-43 / 64) true)
            (Tree.split
              (Tree.witness (-96 / 71) false)
              (Tree.witness (25 / 192) false))))))
    (Tree.witness (25 / 192) false))

private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRRLRRRLL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (13 / 16), (27 / 32), (3 / 8), (13 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (13 / 16), (27 / 32), (3 / 8), (13 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLRRLRLLRRRRRLRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRLRLLRRRRRLRRRLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.witness (-96 / 71) false)))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 47) false)
                  (Tree.witness (-55 / 192) true))
                (Tree.split
                  (Tree.witness (-64 / 47) false)
                  (Tree.witness (-1638027 / 6250000) true))))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.witness (-53 / 192) true)))

private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRRLRRRLRLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-17 / 64), (19 / 32), (5 / 8), (13 / 16), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-17 / 64), (19 / 32), (5 / 8), (13 / 16), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) 2 cover5LLRRRRRRRLRLLRRLRLLRRRRRLRRRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRLRLLRRRRRLRRRLRLRLTree : Tree :=
  (Tree.split
    (Tree.witness (64 / 15) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-53 / 192) true)
          (Tree.witness (48 / 11) true))
        (Tree.split
          (Tree.witness (25 / 192) false)
          (Tree.witness (64 / 15) true)))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRRLRRRLRLRL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-17 / 64), (-1 / 4), (19 / 32), (39 / 64), (13 / 16), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-17 / 64), (-1 / 4), (19 / 32), (39 / 64), (13 / 16), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLRRLRLLRRRRRLRRRLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRLRLLRRRRRLRRRLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (96 / 23) true)
          (Tree.witness (-64 / 47) false))
        (Tree.witness (64 / 15) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 23) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-53 / 192) true)
                    (Tree.witness (-64 / 47) false))
                  (Tree.witness (64 / 15) true))
                (Tree.witness (25 / 192) false))
              (Tree.witness (-9 / 32) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 35) false)
              (Tree.split
                (Tree.witness (96 / 23) true)
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.witness (64 / 15) true))))
            (Tree.split
              (Tree.witness (-64 / 47) false)
              (Tree.split
                (Tree.witness (-48 / 35) false)
                (Tree.split
                  (Tree.witness (-9 / 32) true)
                  (Tree.witness (96 / 23) true))))))
        (Tree.witness (96 / 23) true)))
    (Tree.split
      (Tree.witness (64 / 15) true)
      (Tree.split
        (Tree.witness (-55 / 192) true)
        (Tree.witness (64 / 15) true))))

private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRRLRRRLRLRRL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-17 / 64), (-1 / 4), (39 / 64), (5 / 8), (13 / 16), (53 / 64), (13 / 32), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-17 / 64), (-1 / 4), (39 / 64), (5 / 8), (13 / 16), (53 / 64), (13 / 32), (7 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLRRLRLLRRRRRLRRRLRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRLRLLRRRRRLRRRLRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 47) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-13 / 48) true))
          (Tree.witness (-96 / 71) false))
        (Tree.split
          (Tree.witness (64 / 15) true)
          (Tree.witness (-64 / 47) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 8) false)
              (Tree.witness (-9 / 32) true))
            (Tree.witness (25 / 192) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 47) false)
              (Tree.split
                (Tree.witness (-53 / 192) true)
                (Tree.split
                  (Tree.witness (-55 / 192) true)
                  (Tree.split
                    (Tree.witness (-53 / 192) true)
                    (Tree.witness (-64 / 47) false)))))
            (Tree.split
              (Tree.witness (1 / 8) false)
              (Tree.witness (-53 / 192) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 15) true)
            (Tree.split
              (Tree.witness (1 / 8) false)
              (Tree.witness (64 / 15) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 47) false)
              (Tree.witness (96 / 23) true))
            (Tree.split
              (Tree.witness (25 / 192) false)
              (Tree.split
                (Tree.witness (-48 / 35) false)
                (Tree.witness (25 / 192) false)))))))
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.witness (64 / 15) true))
      (Tree.split
        (Tree.witness (-7 / 24) true)
        (Tree.witness (96 / 23) true))))

private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRRLRRRLRLRRR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-17 / 64), (-1 / 4), (39 / 64), (5 / 8), (53 / 64), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-17 / 64), (-1 / 4), (39 / 64), (5 / 8), (53 / 64), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLRRLRLLRRRRRLRRRLRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRRLRRRLRLRR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-17 / 64), (-1 / 4), (39 / 64), (5 / 8), (13 / 16), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-17 / 64), (-1 / 4), (39 / 64), (5 / 8), (13 / 16), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) 3 = (⟨(-5 / 32), (-9 / 64), (-17 / 64), (-1 / 4), (39 / 64), (5 / 8), (13 / 16), (53 / 64), (13 / 32), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-17 / 64), (-1 / 4), (39 / 64), (5 / 8), (13 / 16), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) 3 = (⟨(-5 / 32), (-9 / 64), (-17 / 64), (-1 / 4), (39 / 64), (5 / 8), (53 / 64), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-17 / 64), (-1 / 4), (39 / 64), (5 / 8), (13 / 16), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRRLRRRLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRRLRRRLRLRRR)


private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRRLRRRLRLR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-17 / 64), (-1 / 4), (19 / 32), (5 / 8), (13 / 16), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-17 / 64), (-1 / 4), (19 / 32), (5 / 8), (13 / 16), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) 2 = (⟨(-5 / 32), (-9 / 64), (-17 / 64), (-1 / 4), (19 / 32), (39 / 64), (13 / 16), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-17 / 64), (-1 / 4), (19 / 32), (5 / 8), (13 / 16), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) 2 = (⟨(-5 / 32), (-9 / 64), (-17 / 64), (-1 / 4), (39 / 64), (5 / 8), (13 / 16), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-17 / 64), (-1 / 4), (19 / 32), (5 / 8), (13 / 16), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRRLRRRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRRLRRRLRLRR)


private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRRLRRRLRL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (13 / 16), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (13 / 16), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) 1 = (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-17 / 64), (19 / 32), (5 / 8), (13 / 16), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (13 / 16), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) 1 = (⟨(-5 / 32), (-9 / 64), (-17 / 64), (-1 / 4), (19 / 32), (5 / 8), (13 / 16), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (13 / 16), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRRLRRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRRLRRRLRLR)

private def cover5LLRRRRRRRLRLLRRLRLLRRRRRLRRRLRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-53 / 192) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-55 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (1 / 8) false)
                  (Tree.witness (-7 / 24) true))
                (Tree.witness (-53 / 192) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (25 / 192) false)
                  (Tree.witness (-55 / 192) true))
                (Tree.split
                  (Tree.witness (1 / 8) false)
                  (Tree.witness (-55 / 192) true)))))
          (Tree.witness (1 / 8) false))
        (Tree.witness (-19 / 64) true))
      (Tree.split
        (Tree.witness (1 / 8) false)
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRRLRRRLRRL : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-17 / 64), (19 / 32), (5 / 8), (13 / 16), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-17 / 64), (19 / 32), (5 / 8), (13 / 16), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) 2 cover5LLRRRRRRRLRLLRRLRLLRRRRRLRRRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRLRLLRRRRRLRRRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (1 / 8) false)
            (Tree.split
              (Tree.witness (64 / 15) true)
              (Tree.witness (1 / 8) false)))
          (Tree.witness (48 / 11) true))
        (Tree.witness (1 / 8) false))
      (Tree.witness (64 / 15) true))
    (Tree.split
      (Tree.witness (23 / 192) false)
      (Tree.witness (-53 / 192) true)))

private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRRLRRRLRRRL : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-17 / 64), (-1 / 4), (19 / 32), (39 / 64), (13 / 16), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-9 / 64), (-1 / 8), (-17 / 64), (-1 / 4), (19 / 32), (39 / 64), (13 / 16), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLRRLRLLRRRRRLRRRLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRLRLLRRRRRLRRRLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25 / 192) false)
                (Tree.witness (96 / 23) true))
              (Tree.witness (25 / 192) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-43 / 64) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-9 / 32) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-43 / 64) true)
                          (Tree.witness (-55 / 192) true))
                        (Tree.split
                          (Tree.witness (-43 / 64) true)
                          (Tree.witness (-55 / 192) true))))
                    (Tree.witness (64 / 15) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25 / 192) false)
                      (Tree.witness (-43 / 64) true))
                    (Tree.witness (-43 / 64) true))))
              (Tree.split
                (Tree.witness (-43 / 64) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-53 / 192) true)
                    (Tree.split
                      (Tree.witness (96 / 23) true)
                      (Tree.witness (-2 / 3) true)))
                  (Tree.witness (1 / 8) false)))))
          (Tree.split
            (Tree.witness (64 / 15) true)
            (Tree.witness (-2 / 3) true)))
        (Tree.split
          (Tree.witness (25 / 192) false)
          (Tree.witness (-43 / 64) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-9 / 32) true)
          (Tree.witness (64 / 15) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-55 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-7 / 24) true)
                    (Tree.witness (96 / 23) true))
                  (Tree.witness (25 / 192) false))
                (Tree.witness (-19 / 64) true))
              (Tree.split
                (Tree.witness (25 / 192) false)
                (Tree.witness (-19 / 64) true))))
          (Tree.witness (96 / 23) true))))
    (Tree.split
      (Tree.witness (25 / 192) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-55 / 192) true)
          (Tree.split
            (Tree.witness (64 / 15) true)
            (Tree.split
              (Tree.witness (96 / 23) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 23) true)
                  (Tree.witness (1 / 8) false))
                (Tree.witness (-55 / 192) true)))))
        (Tree.split
          (Tree.witness (-9 / 32) true)
          (Tree.split
            (Tree.witness (1 / 8) false)
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 8) false)
                (Tree.witness (96 / 23) true))
              (Tree.witness (1 / 8) false)))))))

private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRRLRRRLRRRR : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-17 / 64), (-1 / 4), (39 / 64), (5 / 8), (13 / 16), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-9 / 64), (-1 / 8), (-17 / 64), (-1 / 4), (39 / 64), (5 / 8), (13 / 16), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLRRLRLLRRRRRLRRRLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRRLRRRLRRR : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-17 / 64), (-1 / 4), (19 / 32), (5 / 8), (13 / 16), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-9 / 64), (-1 / 8), (-17 / 64), (-1 / 4), (19 / 32), (5 / 8), (13 / 16), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) 2 = (⟨(-9 / 64), (-1 / 8), (-17 / 64), (-1 / 4), (19 / 32), (39 / 64), (13 / 16), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-9 / 64), (-1 / 8), (-17 / 64), (-1 / 4), (19 / 32), (5 / 8), (13 / 16), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) 2 = (⟨(-9 / 64), (-1 / 8), (-17 / 64), (-1 / 4), (39 / 64), (5 / 8), (13 / 16), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-9 / 64), (-1 / 8), (-17 / 64), (-1 / 4), (19 / 32), (5 / 8), (13 / 16), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRRLRRRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRRLRRRLRRRR)


private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRRLRRRLRR : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (13 / 16), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (13 / 16), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) 1 = (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-17 / 64), (19 / 32), (5 / 8), (13 / 16), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (13 / 16), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) 1 = (⟨(-9 / 64), (-1 / 8), (-17 / 64), (-1 / 4), (19 / 32), (5 / 8), (13 / 16), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (13 / 16), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRRLRRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRRLRRRLRRR)


private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRRLRRRLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (13 / 16), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (13 / 16), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) 0 = (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (13 / 16), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (13 / 16), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) 0 = (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (13 / 16), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (13 / 16), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRRLRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRRLRRRLRR)


private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRRLRRRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (13 / 16), (27 / 32), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (13 / 16), (27 / 32), (3 / 8), (7 / 16)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (13 / 16), (27 / 32), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (13 / 16), (27 / 32), (3 / 8), (7 / 16)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (13 / 16), (27 / 32), (13 / 32), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (13 / 16), (27 / 32), (3 / 8), (7 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRRLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRRLRRRLR)

private def cover5LLRRRRRRRLRLLRRLRLLRRRRRLRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (1 / 8) false)
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (96 / 23) true))
                (Tree.witness (23 / 192) false))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (23 / 192) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-96 / 71) false))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (25 / 192) false)
                        (Tree.witness (-13 / 48) true))
                      (Tree.witness (25 / 192) false))
                    (Tree.witness (-64 / 47) false)))
                (Tree.witness (25 / 192) false))
              (Tree.witness (-53 / 192) true))
            (Tree.split
              (Tree.witness (25 / 192) false)
              (Tree.witness (-1638027 / 6250000) true)))))
      (Tree.split
        (Tree.witness (1 / 8) false)
        (Tree.split
          (Tree.witness (1 / 8) false)
          (Tree.split
            (Tree.split
              (Tree.witness (23 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-9 / 32) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (1 / 8) false)
                        (Tree.witness (-55 / 192) true))
                      (Tree.witness (-53 / 192) true))))
                (Tree.witness (23 / 192) false)))
            (Tree.witness (23 / 192) false))))))

private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRRLRRRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (27 / 32), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (27 / 32), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLRRLRLLRRRRRLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRRLRRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 3 = (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (13 / 16), (27 / 32), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 3 = (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (27 / 32), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRRLRRRR)


private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRRLRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 2 = (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (9 / 16), (19 / 32), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 2 = (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRRLRRR)


private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRRLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 1 = (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 1 = (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRRLRR)


private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRRL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 0 = (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 0 = (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRRLR)

private def cover5LLRRRRRRRLRLLRRLRLLRRRRRRTree : Tree :=
  (Tree.witness (-19 / 64) true)

private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 0 cover5LLRRRRRRRLRLLRRLRLLRRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 4 = (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 4 = (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRRR)

public theorem cover5LLRRRRRRRLRLLRRLRLLRRRRR_checked : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := cover5LLRRRRRRRLRLLRRLRLLRRRRR

end CFM.Six.PhaseCover
