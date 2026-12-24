module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover2RLLLLRLTree : Tree :=
  (Tree.split
    (Tree.witness (16) false)
    (Tree.split
      (Tree.split
        (Tree.witness (-64 / 19) true)
        (Tree.witness (96 / 7) false))
      (Tree.witness (192 / 19) false)))

private theorem cover2RLLLLRL : Exterior true false true (⟨(1 / 2), (1), (-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (1), (-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 cover2RLLLLRLTree (by decide +kernel)

private def cover2RLLLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192 / 5) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-23 / 48) true)
              (Tree.witness (192 / 11) false))
            (Tree.witness (16) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-25 / 48) true)
              (Tree.split
                (Tree.witness (24) false)
                (Tree.witness (-13 / 24) true)))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (24) false)
                (Tree.witness (-113 / 192) true)))))
        (Tree.split
          (Tree.witness (24) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (64) false)
                (Tree.witness (-109 / 192) true))
              (Tree.witness (16) false))
            (Tree.witness (64 / 5) false)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 5) false)
              (Tree.witness (-1 / 96) false))
            (Tree.split
              (Tree.witness (-192 / 47) true)
              (Tree.witness (1 / 192) false)))
          (Tree.split
            (Tree.witness (-1 / 64) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-169 / 192) true)
                (Tree.witness (64 / 3) false))
              (Tree.witness (-1 / 32) false))))
        (Tree.split
          (Tree.split
            (Tree.witness (1 / 96) false)
            (Tree.witness (96 / 5) false))
          (Tree.witness (-5 / 192) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 17) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 13) false)
                (Tree.witness (-89 / 192) true))
              (Tree.split
                (Tree.witness (-1 / 64) false)
                (Tree.witness (-11 / 24) true)))
            (Tree.split
              (Tree.witness (12) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (96 / 7) false)
                    (Tree.witness (-1 / 48) false))
                  (Tree.witness (-1 / 48) false))
                (Tree.witness (64 / 7) false)))))
        (Tree.witness (32 / 3) false))))

private theorem cover2RLLLLRRL : Exterior true false true (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 cover2RLLLLRRLTree (by decide +kernel)

private def cover2RLLLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 13) true)
          (Tree.witness (-155 / 192) true))
        (Tree.split
          (Tree.witness (-24 / 7) true)
          (Tree.witness (-151 / 192) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 5) false)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (32 / 3) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (192 / 13) false)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.witness (12) false)
          (Tree.split
            (Tree.witness (192 / 17) false)
            (Tree.witness (-37 / 48) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 23) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-167 / 192) true)
              (Tree.split
                (Tree.witness (-31 / 32) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1 / 48) false)
                      (Tree.witness (-23 / 24) true))
                    (Tree.witness (-187 / 192) true))
                  (Tree.witness (-1 / 96) false))))
            (Tree.witness (-23 / 24) true)))
        (Tree.split
          (Tree.witness (-96 / 25) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-85 / 96) true)
              (Tree.witness (-5 / 192) false))
            (Tree.witness (-47 / 48) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (32 / 3) false)
          (Tree.split
            (Tree.split
              (Tree.witness (12) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (12) false)
                    (Tree.split
                      (Tree.witness (32 / 3) false)
                      (Tree.split
                        (Tree.witness (64 / 5) false)
                        (Tree.split
                          (Tree.witness (-95 / 96) true)
                          (Tree.witness (32 / 3) false)))))
                  (Tree.witness (12) false))
                (Tree.witness (192 / 19) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (-167 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 3) false)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (32 / 3) false)))
              (Tree.split
                (Tree.witness (-192 / 37) true)
                (Tree.witness (96 / 11) false)))))
        (Tree.witness (48 / 5) false))))

private theorem cover2RLLLLRRR : Exterior true false true (⟨(1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 cover2RLLLLRRRTree (by decide +kernel)


private theorem cover2RLLLLRR : Exterior true false true (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover2RLLLLRRL) (hr.symm ▸ cover2RLLLLRRR)


private theorem cover2RLLLLR : Exterior true false true (⟨(1 / 2), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(1 / 2), (1), (-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover2RLLLLRL) (hr.symm ▸ cover2RLLLLRR)

public theorem cover2RLLLLR_checked : Exterior true false true (⟨(1 / 2), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := cover2RLLLLR
private def cover5LLRRRRLLLLRRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-47 / 192) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-192 / 83) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-192 / 85) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-25 / 96) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.witness (11 / 64) false))
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.witness (-192 / 83) true))))
                    (Tree.witness (11 / 64) false))
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-192 / 85) true)
                  (Tree.witness (-1638027 / 6250000) true))))))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.witness (-16 / 7) true)
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRLLLLRRRLLLL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (1 / 4), (1 / 2), (0), (1 / 4), (0), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (1 / 4), (1 / 2), (0), (1 / 4), (0), (1 / 4)⟩ : Box) 2 cover5LLRRRRLLLLRRRLLLLTree (by decide +kernel)

private def cover5LLRRRRLLLLRRRLLLRLLTree : Tree :=
  (Tree.witness (-3 / 8) true)

private theorem cover5LLRRRRLLLLRRRLLLRLL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (0), (1 / 8), (0), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (0), (1 / 8), (0), (1 / 4)⟩ : Box) 4 cover5LLRRRRLLLLRRRLLLRLLTree (by decide +kernel)

private def cover5LLRRRRLLLLRRRLLLRLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-47 / 192) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-16 / 7) true)
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.witness (192 / 29) true))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 31) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (192 / 31) true)))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 83) true)
                    (Tree.witness (17 / 96) false))
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.witness (6) true)))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.witness (-59 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 85) true)
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 5) true)
                (Tree.split
                  (Tree.witness (-16 / 7) true)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-16 / 7) true)))
          (Tree.split
            (Tree.witness (-192 / 83) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-16 / 7) true)
                      (Tree.witness (32 / 5) true))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (192 / 31) true)
                        (Tree.witness (-103 / 192) true))
                      (Tree.witness (-101 / 192) true)))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 85) true)
                      (Tree.split
                        (Tree.witness (32 / 5) true)
                        (Tree.witness (-16 / 7) true)))
                    (Tree.split
                      (Tree.witness (-16 / 7) true)
                      (Tree.split
                        (Tree.witness (6) true)
                        (Tree.witness (-35 / 64) true))))
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (6) true)))))
              (Tree.witness (-96 / 41) true))))
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRLLLLRRRLLLRLRLLL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-5 / 8), (-9 / 16), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (0), (1 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-5 / 8), (-9 / 16), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (0), (1 / 8)⟩ : Box) 2 cover5LLRRRRLLLLRRRLLLRLRLLLTree (by decide +kernel)

private def cover5LLRRRRLLLLRRRLLLRLRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (192 / 29) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 29) true)
          (Tree.witness (-89 / 192) true))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 5) true)
              (Tree.split
                (Tree.witness (192 / 31) true)
                (Tree.split
                  (Tree.witness (-192 / 83) true)
                  (Tree.witness (6) true))))
            (Tree.witness (32 / 5) true))
          (Tree.split
            (Tree.split
              (Tree.witness (6) true)
              (Tree.split
                (Tree.witness (-101 / 192) true)
                (Tree.split
                  (Tree.witness (-9 / 16) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-96 / 41) true)
                      (Tree.witness (-25 / 48) true))
                    (Tree.witness (-17 / 32) true)))))
            (Tree.split
              (Tree.witness (192 / 29) true)
              (Tree.witness (-35 / 64) true))))
        (Tree.witness (-7 / 24) true))))

private theorem cover5LLRRRRLLLLRRRLLLRLRLLR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-9 / 16), (-1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (0), (1 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-9 / 16), (-1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (0), (1 / 8)⟩ : Box) 2 cover5LLRRRRLLLLRRRLLLRLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRLLLLRRRLLLRLRLL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (0), (1 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (0), (1 / 8)⟩ : Box) 1 = (⟨(-1 / 4), (-3 / 16), (-5 / 8), (-9 / 16), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (0), (1 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (0), (1 / 8)⟩ : Box) 1 = (⟨(-1 / 4), (-3 / 16), (-9 / 16), (-1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (0), (1 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (0), (1 / 8)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRLLLLRRRLLLRLRLLL) (hr.symm ▸ cover5LLRRRRLLLLRRRLLLRLRLLR)

private def cover5LLRRRRLLLLRRRLLLRLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-13 / 48) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (32 / 5) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-101 / 192) true)
                  (Tree.witness (-1638027 / 6250000) true))))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (11 / 64) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (11 / 64) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (35 / 192) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (1 / 6) false)
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.split
              (Tree.witness (192 / 31) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (17 / 96) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (1 / 6) false)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (1 / 6) false))))))
          (Tree.witness (1 / 6) false))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.witness (-27 / 64) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-16 / 7) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-192 / 83) true))
              (Tree.witness (-192 / 85) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-17 / 32) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (11 / 64) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.witness (192 / 31) true)
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.split
                            (Tree.witness (-103 / 192) true)
                            (Tree.witness (-1638027 / 6250000) true)))))
                    (Tree.witness (17 / 96) false))))
              (Tree.split
                (Tree.witness (-17 / 32) true)
                (Tree.witness (-96 / 41) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-103 / 192) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (31 / 192) false))
              (Tree.witness (-16 / 7) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-97 / 192) true)
                (Tree.witness (31 / 192) false))
              (Tree.witness (-107 / 192) true))))
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRLLLLRRRLLLRLRLRL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-5 / 8), (-9 / 16), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (0), (1 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-5 / 8), (-9 / 16), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (0), (1 / 8)⟩ : Box) 2 cover5LLRRRRLLLLRRRLLLRLRLRLTree (by decide +kernel)

private def cover5LLRRRRLLLLRRRLLLRLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (32 / 5) true)
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 31) true)
          (Tree.witness (31 / 192) false))
        (Tree.witness (192 / 31) true)))
    (Tree.split
      (Tree.witness (-11 / 24) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-9 / 16) true)
                  (Tree.witness (-7 / 24) true))
                (Tree.split
                  (Tree.witness (-107 / 192) true)
                  (Tree.split
                    (Tree.witness (6) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (1 / 6) false)
                        (Tree.witness (-35 / 64) true))
                      (Tree.witness (-103 / 192) true)))))
              (Tree.witness (-53 / 96) true))
            (Tree.witness (-101 / 192) true))
          (Tree.witness (-13 / 24) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (6) true))
          (Tree.split
            (Tree.witness (-59 / 192) true)
            (Tree.split
              (Tree.witness (192 / 31) true)
              (Tree.witness (-25 / 48) true)))))))

private theorem cover5LLRRRRLLLLRRRLLLRLRLRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-9 / 16), (-1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (0), (1 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-9 / 16), (-1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (0), (1 / 8)⟩ : Box) 2 cover5LLRRRRLLLLRRRLLLRLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRLLLLRRRLLLRLRLR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (0), (1 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (0), (1 / 8)⟩ : Box) 1 = (⟨(-3 / 16), (-1 / 8), (-5 / 8), (-9 / 16), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (0), (1 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (0), (1 / 8)⟩ : Box) 1 = (⟨(-3 / 16), (-1 / 8), (-9 / 16), (-1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (0), (1 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (0), (1 / 8)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRLLLLRRRLLLRLRLRL) (hr.symm ▸ cover5LLRRRRLLLLRRRLLLRLRLRR)


private theorem cover5LLRRRRLLLLRRRLLLRLRL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (0), (1 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (0), (1 / 8)⟩ : Box) 0 = (⟨(-1 / 4), (-3 / 16), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (0), (1 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (0), (1 / 8)⟩ : Box) 0 = (⟨(-3 / 16), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (0), (1 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (0), (1 / 8)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRLLLLRRRLLLRLRLL) (hr.symm ▸ cover5LLRRRRLLLLRRRLLLRLRLR)

private def cover5LLRRRRLLLLRRRLLLRLRRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRLLLLRRRLLLRLRR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (1 / 8), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (1 / 8), (1 / 4)⟩ : Box) 0 cover5LLRRRRLLLLRRRLLLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRLLLLRRRLLLRLR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (0), (1 / 4)⟩ : Box) 4 = (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (0), (1 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (0), (1 / 4)⟩ : Box) 4 = (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (0), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRLLLLRRRLLLRLRL) (hr.symm ▸ cover5LLRRRRLLLLRRRLLLRLRR)


private theorem cover5LLRRRRLLLLRRRLLLRL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (0), (1 / 4), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (0), (1 / 4), (0), (1 / 4)⟩ : Box) 3 = (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (0), (1 / 8), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (0), (1 / 4), (0), (1 / 4)⟩ : Box) 3 = (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (0), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (0), (1 / 4), (0), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRLLLLRRRLLLRLL) (hr.symm ▸ cover5LLRRRRLLLLRRRLLLRLR)

private def cover5LLRRRRLLLLRRRLLLRRTree : Tree :=
  (Tree.split
    (Tree.witness (-15 / 32) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-29 / 64) true)
              (Tree.witness (-96 / 41) true))
            (Tree.witness (-11 / 24) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-31 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 83) true)
                    (Tree.witness (-53 / 96) true))
                  (Tree.witness (-107 / 192) true))
                (Tree.witness (-59 / 192) true)))
            (Tree.witness (-101 / 192) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-95 / 192) true)
              (Tree.split
                (Tree.witness (-103 / 192) true)
                (Tree.witness (-3 / 8) true)))
            (Tree.witness (-103 / 192) true))
          (Tree.witness (-1 / 2) true)))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRLLLLRRRLLLRR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (0), (1 / 4), (0), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (0), (1 / 4), (0), (1 / 4)⟩ : Box) 3 cover5LLRRRRLLLLRRRLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRLLLLRRRLLLR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (0), (1 / 4)⟩ : Box) 2 = (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (0), (1 / 4), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (0), (1 / 4)⟩ : Box) 2 = (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (0), (1 / 4), (0), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (0), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRLLLLRRRLLLRL) (hr.symm ▸ cover5LLRRRRLLLLRRRLLLRR)


private theorem cover5LLRRRRLLLLRRRLLL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (0), (1 / 4)⟩ : Box) 1 = (⟨(-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (1 / 4), (1 / 2), (0), (1 / 4), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (0), (1 / 4)⟩ : Box) 1 = (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (0), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (0), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRLLLLRRRLLLL) (hr.symm ▸ cover5LLRRRRLLLLRRRLLLR)

private def cover5LLRRRRLLLLRRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-19 / 48) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (31 / 192) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-16 / 7) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (1 / 6) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.split
                (Tree.witness (-83 / 192) true)
                (Tree.split
                  (Tree.witness (1 / 6) false)
                  (Tree.witness (-1638027 / 6250000) true)))))
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.witness (-91 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-24 / 11) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-1 / 2) true)
                (Tree.witness (-192 / 85) true))
              (Tree.witness (-13 / 24) true)))
          (Tree.split
            (Tree.witness (-24 / 11) true)
            (Tree.witness (-1 / 2) true)))
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRLLLLRRRLLRL : Exterior false true false (⟨(-1 / 8), (0), (-3 / 4), (-5 / 8), (1 / 4), (1 / 2), (0), (1 / 4), (0), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (0), (-3 / 4), (-5 / 8), (1 / 4), (1 / 2), (0), (1 / 4), (0), (1 / 4)⟩ : Box) 2 cover5LLRRRRLLLLRRRLLRLTree (by decide +kernel)

private def cover5LLRRRRLLLLRRRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-83 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-13 / 48) true)))
              (Tree.split
                (Tree.witness (-89 / 192) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-55 / 192) true))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (31 / 192) false))
              (Tree.split
                (Tree.witness (-49 / 96) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.witness (15679283 / 100000000) false))
                        (Tree.witness (-101 / 192) true))
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-25 / 48) true)
                          (Tree.witness (15679283 / 100000000) false))
                        (Tree.witness (-107 / 192) true)))
                    (Tree.witness (15679283 / 100000000) false))))))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-61 / 192) true)))
    (Tree.witness (-43 / 96) true))

private theorem cover5LLRRRRLLLLRRRLLRR : Exterior false true false (⟨(-1 / 8), (0), (-5 / 8), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (0), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (0), (-5 / 8), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (0), (1 / 4)⟩ : Box) 2 cover5LLRRRRLLLLRRRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRLLLLRRRLLR : Exterior false true false (⟨(-1 / 8), (0), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (0), (1 / 4)⟩ : Box) 1 = (⟨(-1 / 8), (0), (-3 / 4), (-5 / 8), (1 / 4), (1 / 2), (0), (1 / 4), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (0), (1 / 4)⟩ : Box) 1 = (⟨(-1 / 8), (0), (-5 / 8), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (0), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (0), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (0), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRLLLLRRRLLRL) (hr.symm ▸ cover5LLRRRRLLLLRRRLLRR)


private theorem cover5LLRRRRLLLLRRRLL : Exterior false true false (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (0), (1 / 4)⟩ : Box) 0 = (⟨(-1 / 4), (-1 / 8), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (0), (1 / 4)⟩ : Box) 0 = (⟨(-1 / 8), (0), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (0), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (0), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRLLLLRRRLLL) (hr.symm ▸ cover5LLRRRRLLLLRRRLLR)

private def cover5LLRRRRLLLLRRRLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRLLLLRRRLR : Exterior false true false (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (1 / 4), (1 / 2)⟩ : Box) 0 cover5LLRRRRLLLLRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRLLLLRRRL : Exterior false true false (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (0), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (0), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (0), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRLLLLRRRLL) (hr.symm ▸ cover5LLRRRRLLLLRRRLR)

public theorem cover5LLRRRRLLLLRRRL_checked : Exterior false true false (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (0), (1 / 2)⟩ : Box) := cover5LLRRRRLLLLRRRL
private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRRTree : Tree :=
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
          (Tree.split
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
                      (Tree.witness (-60607241 / 100000000) true)))
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-8 / 3) true)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-50000000 / 18699419) true))
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) 3 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRRTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRR_checked : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) := cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRR
private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (15679283 / 100000000) false))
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
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (25000000 / 5300587) true))))
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-50000000 / 38852541) false))
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-50000000 / 38852541) false)))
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
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (15 / 64), (31 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (15 / 64), (31 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLLTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLL_checked : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (15 / 64), (31 / 128)⟩ : Box) := cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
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
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-50000000 / 18699419) true))))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.witness (-50000000 / 18699419) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLLTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLL_checked : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLLLLLLLTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLLLLLLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (1 / 2), (129 / 256), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (1 / 2), (129 / 256), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLLLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLLLLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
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
                            (Tree.split
                              (Tree.witness (15679283 / 100000000) false)
                              (Tree.witness (-60607241 / 100000000) true))
                            (Tree.witness (25000000 / 5300587) true)))
                        (Tree.witness (25000000 / 5300587) true))))
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true))))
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
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.witness (15679283 / 100000000) false)))))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-60607241 / 100000000) true))))
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true))))))
        (Tree.witness (25000000 / 5300587) true)))
    (Tree.witness (25000000 / 5300587) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLLLLLLRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (1 / 4), (33 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLLLLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLLLLLLRRLLLLTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLLLLLLRRLLLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (129 / 256), (259 / 512), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (129 / 256), (259 / 512), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLLLLLLRRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLLLLLLRRLLLRLTree : Tree :=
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
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.witness (15679283 / 100000000) false))
                        (Tree.witness (25000000 / 5300587) true))))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-1638027 / 6250000) true)
                            (Tree.witness (25000000 / 5300587) true))
                          (Tree.witness (15679283 / 100000000) false))
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-1638027 / 6250000) true))))
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true))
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
              (Tree.witness (-1638027 / 6250000) true))))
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
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (15679283 / 100000000) false))))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (25000000 / 5300587) true))))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLLLLLLRRLLLRL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (1 / 4), (65 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (1 / 4), (65 / 256)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLLLLLLRRLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLLLLLLRRLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          Tree.localLeaf)
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (15679283 / 100000000) false))
          Tree.localLeaf))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLLLLLLRRLLLRR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (291 / 512), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (291 / 512), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLLLLLLRRLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLLLLLLRRLLLR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) 3 = (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) 3 = (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (291 / 512), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLLLLLLRRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLLLLLLRRLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLLLLLLRRLLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) 2 = (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (129 / 256), (259 / 512), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) 2 = (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLLLLLLRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLLLLLLRRLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLLLLLLRRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLLLLLLRRLLR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-199 / 512), (-99 / 256), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-199 / 512), (-99 / 256), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLLLLLLRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLLLLLLRRLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) 1 = (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) 1 = (⟨(-23 / 128), (-91 / 512), (-199 / 512), (-99 / 256), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLLLLLLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLLLLLLRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLLLLLLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (15679283 / 100000000) false))))))
        (Tree.witness (15679283 / 100000000) false)))
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (15679283 / 100000000) false))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLLLLLLRRLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLLLLLLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLLLLLLRRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) 0 = (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) 0 = (⟨(-91 / 512), (-45 / 256), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLLLLLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLLLLLLRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLLLLLLRRRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLLLLLLRRR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (65 / 256), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (65 / 256), (33 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLLLLLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLLLLLLRR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLLLLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLLLLLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLLLLLLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 3 = (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 3 = (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLLLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLLLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLLLLLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 2 = (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (1 / 2), (129 / 256), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 2 = (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLLLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLLLLLRTree : Tree :=
  (Tree.witness (25000000 / 5300587) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLLLLLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLLLLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 1 = (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 1 = (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-1638027 / 6250000) true)))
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
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (25000000 / 5300587) true))))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.witness (15679283 / 100000000) false)))))
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (25000000 / 5300587) true)))))
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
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
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (15679283 / 100000000) false))))))))
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (25000000 / 5300587) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLLLLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLLLL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 0 = (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 0 = (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLLLRTree : Tree :=
  (Tree.witness (-17 / 64) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLLLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (33 / 128), (17 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLLL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (1 / 4), (17 / 64)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (1 / 4), (17 / 64)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (1 / 4), (17 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLLRTree : Tree :=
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
                          (Tree.witness (25000000 / 5300587) true)
                          (Tree.witness (15679283 / 100000000) false)))
                      (Tree.witness (15679283 / 100000000) false))))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (15679283 / 100000000) false)))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (15679283 / 100000000) false))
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
                (Tree.witness (15679283 / 100000000) false))))))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false)))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 3 = (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 3 = (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLLR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLL_checked : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLL
private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLLLTree : Tree :=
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
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.split
                      (Tree.witness (-50000000 / 38852541) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (192 / 41) true)
                          (Tree.witness (-50000000 / 38852541) false))
                        (Tree.witness (25000000 / 5300587) true))))
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.split
                      (Tree.witness (-50000000 / 38852541) false)
                      (Tree.split
                        (Tree.witness (-48 / 37) false)
                        (Tree.split
                          (Tree.witness (192 / 41) true)
                          (Tree.witness (-50000000 / 38852541) false))))))
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (-50000000 / 38852541) false)))))
        (Tree.witness (-48 / 37) false))
      (Tree.witness (-50000000 / 38852541) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.witness (192 / 41) true)))))
      (Tree.witness (-50000000 / 38852541) false)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLLL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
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
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (192 / 41) true)
                            (Tree.witness (15679283 / 100000000) false))
                          (Tree.split
                            (Tree.split
                              (Tree.witness (-50000000 / 38852541) false)
                              (Tree.split
                                (Tree.witness (-192 / 149) false)
                                (Tree.split
                                  (Tree.split
                                    (Tree.witness (15679283 / 100000000) false)
                                    (Tree.witness (-50000000 / 38852541) false))
                                  (Tree.witness (25000000 / 5300587) true))))
                            (Tree.witness (-48 / 37) false)))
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
                            (Tree.witness (-59 / 96) true)
                            (Tree.witness (15679283 / 100000000) false))))))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.split
                      (Tree.witness (-50000000 / 38852541) false)
                      (Tree.split
                        (Tree.witness (-48 / 37) false)
                        (Tree.witness (-60607241 / 100000000) true))))
                  (Tree.witness (-192 / 149) false)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.witness (15679283 / 100000000) false))))
                (Tree.witness (-59 / 96) true)))
            (Tree.split
              (Tree.witness (5 / 32) false)
              (Tree.witness (-119 / 192) true))))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (-48 / 37) false))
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
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-5 / 8) true))
            (Tree.witness (15679283 / 100000000) false))))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) 0 = (⟨(-3 / 16), (-23 / 128), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) 0 = (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLLR)

public theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLL_checked : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLL
private def cover5LLRRRRRRRLRLLLRLRLLLRLLRRLLLTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRRLLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-55 / 192) true)
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.split
                  (Tree.witness (-19 / 64) true)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (-1638027 / 6250000) true))))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRRLLRL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (5 / 16), (3 / 8)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-9 / 32) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-53 / 192) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (32 / 7) true)))
              (Tree.witness (-1638027 / 6250000) true)))))
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-9 / 32) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-7 / 24) true)
                  (Tree.witness (192 / 41) true))
                (Tree.split
                  (Tree.witness (-7 / 24) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (192 / 41) true)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-19 / 64) true))))))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-55 / 192) true)
                  (Tree.split
                    (Tree.witness (-9 / 32) true)
                    (Tree.split
                      (Tree.witness (32 / 7) true)
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-9 / 32) true)
                            (Tree.witness (32 / 7) true))
                          (Tree.split
                            (Tree.witness (-9 / 32) true)
                            (Tree.witness (32 / 7) true)))
                        (Tree.witness (-1638027 / 6250000) true)))))
                (Tree.split
                  (Tree.witness (-55 / 192) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (32 / 7) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-53 / 192) true)
                          (Tree.split
                            (Tree.witness (-55 / 192) true)
                            (Tree.witness (32 / 7) true)))
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-9 / 32) true)
                            (Tree.witness (-60607241 / 100000000) true))
                          (Tree.witness (-60607241 / 100000000) true))
                        (Tree.witness (-7 / 24) true))
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-53 / 192) true)
                            (Tree.witness (-119 / 192) true))
                          (Tree.witness (-60607241 / 100000000) true))
                        (Tree.witness (-7 / 24) true))))))
              (Tree.witness (-1638027 / 6250000) true))))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRRLLRR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRRLLR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 3 = (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 3 = (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRRLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 2 = (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 2 = (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRRLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRRLRTree : Tree :=
  (Tree.witness (32 / 7) true)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRRLR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRRL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 1 = (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 1 = (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRRRLLTree : Tree :=
  (Tree.witness (-53 / 192) true)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRRRLL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-29 / 96) true)
        (Tree.split
          (Tree.witness (-55 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-31 / 96) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-19 / 64) true)
                  (Tree.witness (192 / 41) true))
                (Tree.split
                  (Tree.witness (-7 / 24) true)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-5 / 16) true)))))
      (Tree.split
        (Tree.witness (-19 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-19 / 64) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (-39 / 64) true))
              (Tree.witness (-61 / 192) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-31 / 96) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-5 / 16) true))))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRRRLRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (5 / 16), (3 / 8)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRRRLRRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-7 / 24) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-9 / 32) true)
            (Tree.split
              (Tree.witness (-7 / 24) true)
              (Tree.witness (192 / 41) true)))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-53 / 192) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-9 / 32) true)
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-55 / 192) true)
                        (Tree.witness (-60607241 / 100000000) true))
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-1638027 / 6250000) true))))))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-55 / 192) true)
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-7 / 24) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-59 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-59 / 96) true)
                    (Tree.witness (-19 / 64) true))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-9 / 32) true)
                        (Tree.witness (-5 / 8) true))
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-7 / 24) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-7 / 24) true))
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-55 / 192) true)))))
            (Tree.split
              (Tree.split
                (Tree.witness (-55 / 192) true)
                (Tree.split
                  (Tree.witness (-59 / 96) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-7 / 24) true))
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-7 / 24) true)))
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-29 / 96) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRRRLRRLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (5 / 16), (11 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRRRLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRRRLRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-55 / 192) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-7 / 24) true)
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.witness (-55 / 192) true)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-55 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.split
                    (Tree.witness (7 / 48) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-7 / 24) true))
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-7 / 24) true)))))
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-119 / 192) true)
                  (Tree.witness (9 / 64) false))
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (-29 / 96) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-53 / 192) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-19 / 64) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRRRLRRLR : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-9 / 64), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (5 / 16), (11 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRRRLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRRRLRRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (5 / 16), (11 / 32)⟩ : Box) 0 = (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (5 / 16), (11 / 32)⟩ : Box) 0 = (⟨(-9 / 64), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (5 / 16), (11 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRRRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRRRLRRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRRRLRRRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRRRLRRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (11 / 32), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (11 / 32), (3 / 8)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRRRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRRRLRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRRRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRRRLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 3 = (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 3 = (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRRRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 2 = (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 2 = (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRRRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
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
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (32 / 7) true)
                        (Tree.witness (-60607241 / 100000000) true))
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (32 / 7) true))))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (32 / 7) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-7 / 24) true)
                        (Tree.witness (-60607241 / 100000000) true))
                      (Tree.witness (-5 / 8) true))
                    (Tree.witness (-60607241 / 100000000) true)))))
            (Tree.witness (32 / 7) true)))
        (Tree.witness (192 / 43) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRRRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 1 = (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 1 = (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 0 = (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 0 = (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRRR)

public theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRR_checked : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLLLRLLRR
private def cover5LLRRRRRRRRRRLRLRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-23 / 64) true)
      (Tree.witness (192 / 125) false))
    (Tree.split
      (Tree.witness (-17 / 48) true)
      (Tree.split
        (Tree.split
          (Tree.witness (4) true)
          (Tree.split
            (Tree.split
              (Tree.witness (4) true)
              (Tree.split
                (Tree.witness (-1 / 3) true)
                (Tree.witness (192 / 47) true)))
            (Tree.witness (-17 / 48) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 25) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 17) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-17 / 24) true)
                      (Tree.witness (-37 / 96) true))
                    (Tree.split
                      (Tree.witness (-17 / 24) true)
                      (Tree.witness (-3 / 8) true))))
                (Tree.witness (4) true)))
            (Tree.witness (-3 / 8) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-21 / 64) true)
                (Tree.witness (192 / 49) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1 / 3) true)
                        (Tree.split
                          (Tree.witness (-67 / 192) true)
                          (Tree.witness (-23 / 32) true)))
                      (Tree.witness (-35 / 96) true))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1 / 3) true)
                        (Tree.split
                          (Tree.witness (-11 / 32) true)
                          (Tree.witness (-23 / 32) true)))
                      (Tree.witness (-23 / 64) true)))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-17 / 24) true)
                      (Tree.witness (-35 / 96) true))
                    (Tree.split
                      (Tree.witness (-45 / 64) true)
                      (Tree.witness (-17 / 48) true))))
                (Tree.split
                  (Tree.witness (192 / 49) true)
                  (Tree.witness (-17 / 24) true))))
            (Tree.witness (-17 / 48) true))))))

private theorem cover5LLRRRRRRRRRRLRLRLRRR : Exterior false true false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (5 / 8), (3 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (5 / 8), (3 / 4)⟩ : Box) 0 cover5LLRRRRRRRRRRLRLRLRRRTree (by decide +kernel)

public theorem cover5LLRRRRRRRRRRLRLRLRRR_checked : Exterior false true false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (5 / 8), (3 / 4)⟩ : Box) := cover5LLRRRRRRRRRRLRLRLRRR
private def cover5RLRRRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (96 / 47) false))
                    (Tree.witness (-96 / 11) false))
                  (Tree.witness (-192 / 23) false))
                (Tree.split
                  (Tree.witness (192 / 95) false)
                  (Tree.witness (19 / 192) false)))
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 47) false)
                  (Tree.witness (-192 / 23) false))
                (Tree.split
                  (Tree.witness (192 / 91) false)
                  (Tree.witness (3 / 32) false)))))
          (Tree.witness (-32 / 3) false))
        (Tree.witness (-64 / 7) false))
      (Tree.split
        (Tree.split
          (Tree.witness (7 / 64) false)
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (17 / 192) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 91) false)
                  (Tree.witness (-96 / 47) true))
                (Tree.witness (64 / 31) false))
              (Tree.witness (64 / 31) false)))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-192 / 17) false)))
        (Tree.witness (-32 / 15) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (192 / 91) false))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (1 / 8) false)
              (Tree.witness (192 / 97) false))))
        (Tree.witness (17 / 192) false))))

private theorem cover5RLRRRRLLLL : Exterior false true false (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 cover5RLRRRRLLLLTree (by decide +kernel)

private def cover5RLRRRRLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 25) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 19) false)
                  (Tree.witness (-17 / 48) true))
                (Tree.witness (-32 / 3) false)))
            (Tree.split
              (Tree.witness (192 / 97) false)
              (Tree.split
                (Tree.witness (-59 / 192) true)
                (Tree.split
                  (Tree.witness (-192 / 19) false)
                  (Tree.witness (24 / 13) false)))))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 97) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 19) false)
                  (Tree.split
                    (Tree.witness (-1 / 3) true)
                    (Tree.witness (64 / 33) false)))
                (Tree.witness (-192 / 19) false)))
            (Tree.witness (64 / 33) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 103) false)
              (Tree.witness (-65 / 192) true))
            (Tree.split
              (Tree.witness (48 / 25) false)
              (Tree.witness (-67 / 192) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (15 / 16) true)
              (Tree.split
                (Tree.witness (-17 / 48) true)
                (Tree.witness (-192 / 11) false)))
            (Tree.witness (32 / 17) false))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 5) false)
            (Tree.split
              (Tree.witness (96 / 53) false)
              (Tree.witness (-192 / 17) false)))
          (Tree.split
            (Tree.witness (-12) false)
            (Tree.split
              (Tree.witness (48 / 25) false)
              (Tree.witness (-192 / 17) false))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 53) false)
                (Tree.split
                  (Tree.witness (-192 / 13) false)
                  (Tree.witness (192 / 109) false)))
              (Tree.witness (-96 / 7) false))
            (Tree.split
              (Tree.witness (64 / 35) false)
              (Tree.split
                (Tree.witness (192 / 109) false)
                (Tree.witness (-16) false))))
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 53) false)
              (Tree.witness (-64 / 5) false))
            (Tree.witness (16 / 9) false)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-32 / 3) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-35 / 96) true)
                (Tree.witness (-32 / 3) false))
              (Tree.witness (-12) false)))
          (Tree.witness (-96 / 7) false))
        (Tree.witness (-31 / 96) true))
      (Tree.witness (-64 / 5) false)))

private theorem cover5RLRRRRLLLRLL : Exterior false true false (⟨(1 / 2), (3 / 4), (-1), (-3 / 4), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound false true false (⟨(1 / 2), (3 / 4), (-1), (-3 / 4), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 2 cover5RLRRRRLLLRLLTree (by decide +kernel)

private def cover5RLRRRRLLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (32 / 17) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 25) false)
              (Tree.split
                (Tree.witness (32 / 17) false)
                (Tree.witness (-96 / 7) false)))
            (Tree.witness (32 / 17) false))
          (Tree.witness (192 / 103) false))
        (Tree.witness (192 / 107) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-73 / 192) true)
                (Tree.witness (-96 / 7) false))
              (Tree.witness (3 / 64) false))
            (Tree.witness (3 / 64) false))
          (Tree.witness (13 / 192) false))
        (Tree.witness (-35 / 96) true))
      (Tree.split
        (Tree.witness (-96 / 7) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 5) false)
            (Tree.split
              (Tree.witness (192 / 109) false)
              (Tree.witness (-96 / 5) false)))
          (Tree.split
            (Tree.witness (-192 / 13) false)
            (Tree.split
              (Tree.witness (96 / 53) false)
              (Tree.witness (-16) false)))))))

private theorem cover5RLRRRRLLLRLR : Exterior false true false (⟨(1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound false true false (⟨(1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 2 cover5RLRRRRLLLRLRTree (by decide +kernel)


private theorem cover5RLRRRRLLLRL : Exterior false true false (⟨(1 / 2), (3 / 4), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (3 / 4), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 1 = (⟨(1 / 2), (3 / 4), (-1), (-3 / 4), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (3 / 4), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 1 = (⟨(1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(1 / 2), (3 / 4), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 1 (hl.symm ▸ cover5RLRRRRLLLRLL) (hr.symm ▸ cover5RLRRRRLLLRLR)

private def cover5RLRRRRLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (32 / 17) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-12) false)
              (Tree.witness (24 / 13) false))
            (Tree.witness (96 / 53) false))
          (Tree.witness (96 / 55) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 7) false)
            (Tree.split
              (Tree.witness (-64 / 31) true)
              (Tree.split
                (Tree.witness (96 / 49) false)
                (Tree.witness (-48 / 23) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 11) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-3 / 8) true)
                  (Tree.witness (-192 / 13) false))
                (Tree.witness (-64 / 3) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-96 / 7) false)
                    (Tree.witness (-35 / 96) true))
                  (Tree.witness (-64 / 5) false))
                (Tree.witness (-192 / 85) true))
              (Tree.split
                (Tree.witness (32 / 17) false)
                (Tree.split
                  (Tree.witness (-73 / 192) true)
                  (Tree.witness (-96 / 41) true))))))
        (Tree.witness (-64 / 5) false)))
    (Tree.split
      (Tree.witness (32 / 17) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (11 / 192) false)
            (Tree.witness (192 / 101) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 101) false)
                (Tree.witness (-23 / 64) true))
              (Tree.witness (192 / 103) false))
            (Tree.witness (24 / 13) false)))
        (Tree.split
          (Tree.witness (-96 / 7) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 13) false)
              (Tree.witness (16 / 9) false))
            (Tree.split
              (Tree.witness (-16) false)
              (Tree.witness (64 / 35) false)))))))

private theorem cover5RLRRRRLLLRR : Exterior false true false (⟨(3 / 4), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound false true false (⟨(3 / 4), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 1 cover5RLRRRRLLLRRTree (by decide +kernel)


private theorem cover5RLRRRRLLLR : Exterior false true false (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 0 = (⟨(1 / 2), (3 / 4), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 0 = (⟨(3 / 4), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 0 (hl.symm ▸ cover5RLRRRRLLLRL) (hr.symm ▸ cover5RLRRRRLLLRR)


private theorem cover5RLRRRRLLL : Exterior false true false (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover5RLRRRRLLLL) (hr.symm ▸ cover5RLRRRRLLLR)

private def cover5RLRRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-50000000 / 18699419) true))
        (Tree.witness (15679283 / 100000000) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 5) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 5) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (16 / 9) false)
                      (Tree.witness (47 / 192) false))
                    (Tree.witness (-192 / 11) false)))
                (Tree.witness (-192 / 7) false)))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-24) false)
                  (Tree.witness (31 / 192) false))
                (Tree.witness (-32) false))))
          (Tree.witness (-16) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 107) false)
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (16 / 9) false)
                    (Tree.witness (-24) false))
                  (Tree.witness (192 / 109) false))
                (Tree.witness (32 / 19) false)))
            (Tree.witness (31 / 192) false))
          (Tree.witness (-24) false)))
      (Tree.split
        (Tree.witness (-192 / 7) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 101) false)
                    (Tree.witness (-192 / 13) false))
                  (Tree.witness (24 / 13) false))
                (Tree.witness (64 / 35) false))
              (Tree.witness (192 / 107) false))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 109) false)
                    (Tree.witness (-64 / 3) false))
                  (Tree.witness (96 / 55) false))
                (Tree.witness (192 / 113) false))))
          (Tree.witness (-64 / 3) false)))))

private theorem cover5RLRRRRLLR : Exterior false true false (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) 4 cover5RLRRRRLLRTree (by decide +kernel)


private theorem cover5RLRRRRLL : Exterior false true false (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover5RLRRRRLLL) (hr.symm ▸ cover5RLRRRRLLR)

private def cover5RLRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-24 / 11) true)
          (Tree.split
            (Tree.witness (17 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-107 / 192) true)
                (Tree.witness (11 / 192) false))
              (Tree.witness (-50000000 / 18699419) true))))
        (Tree.witness (-24 / 11) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 7) false)
                (Tree.witness (-77 / 192) true))
              (Tree.witness (-64 / 5) false))
            (Tree.witness (-32) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 32) false)
                (Tree.witness (-7 / 16) true))
              (Tree.witness (-16) false))
            (Tree.split
              (Tree.witness (1 / 48) false)
              (Tree.witness (-96 / 5) false))))
        (Tree.split
          (Tree.witness (-64 / 3) false)
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 48) false)
              (Tree.witness (-16) false))
            (Tree.split
              (Tree.witness (1 / 192) false)
              (Tree.witness (-50000000 / 18699419) true))))))
    (Tree.split
      (Tree.witness (-50000000 / 18699419) true)
      (Tree.witness (-96 / 5) false)))

private theorem cover5RLRRRRLR : Exterior false true false (⟨(1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) 3 cover5RLRRRRLRTree (by decide +kernel)


private theorem cover5RLRRRRL : Exterior false true false (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover5RLRRRRLL) (hr.symm ▸ cover5RLRRRRLR)

private def cover5RLRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (3 / 32) false)
            (Tree.split
              (Tree.split
                (Tree.witness (3 / 32) false)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (96 / 49) false)))
              (Tree.witness (13 / 192) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (17 / 192) false)
                (Tree.witness (3 / 32) false))
              (Tree.witness (7 / 96) false))
            (Tree.split
              (Tree.witness (64 / 33) false)
              (Tree.witness (13 / 192) false))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 101) false)
              (Tree.split
                (Tree.witness (1 / 32) false)
                (Tree.split
                  (Tree.witness (5 / 96) false)
                  (Tree.witness (12 / 7) false))))
            (Tree.witness (64 / 35) false))
          (Tree.witness (64 / 35) false)))
      (Tree.split
        (Tree.witness (3 / 32) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 107) false)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (12 / 7) false)))
              (Tree.split
                (Tree.split
                  (Tree.witness (11 / 192) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (64 / 37) false)
                        (Tree.witness (11 / 192) false))
                      (Tree.witness (1 / 16) false))
                    (Tree.split
                      (Tree.witness (-64 / 3) false)
                      (Tree.witness (3 / 64) false))))
                (Tree.witness (13 / 192) false)))
            (Tree.split
              (Tree.witness (192 / 107) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (7 / 192) false)
                  (Tree.witness (192 / 109) false))
                (Tree.witness (1 / 24) false))))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 109) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (3 / 64) false)
                  (Tree.witness (12 / 7) false))
                (Tree.witness (1 / 16) false)))
            (Tree.split
              (Tree.witness (192 / 103) false)
              (Tree.witness (1 / 32) false))))))
    (Tree.split
      (Tree.split
        (Tree.witness (5 / 64) false)
        (Tree.witness (5 / 192) false))
      (Tree.split
        (Tree.witness (7 / 96) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-24) false)
            (Tree.witness (1 / 48) false))
          (Tree.witness (5 / 192) false)))))

private theorem cover5RLRRRRR : Exterior false true false (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 cover5RLRRRRRTree (by decide +kernel)


private theorem cover5RLRRRR : Exterior false true false (⟨(1 / 2), (1), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(1 / 2), (1), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover5RLRRRRL) (hr.symm ▸ cover5RLRRRRR)

public theorem cover5RLRRRR_checked : Exterior false true false (⟨(1 / 2), (1), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := cover5RLRRRR

end CFM.Six.PhaseCover
