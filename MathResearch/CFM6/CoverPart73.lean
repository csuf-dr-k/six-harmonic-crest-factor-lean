module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover2RRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-24 / 13) false)
          (Tree.witness (-1) true))
        (Tree.witness (-192 / 91) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-96 / 53) false)
                    (Tree.witness (-23 / 24) true))
                  (Tree.witness (-32 / 17) false))
                (Tree.split
                  (Tree.witness (115 / 192) false)
                  (Tree.split
                    (Tree.witness (59 / 96) false)
                    (Tree.witness (-1 / 24) false))))
              (Tree.witness (-2) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (5 / 8) false))
              (Tree.witness (-1) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-5 / 192) false)
              (Tree.witness (-1) true))
            (Tree.witness (-1) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 31) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-27 / 64) true)
                    (Tree.split
                      (Tree.witness (-29 / 64) true)
                      (Tree.witness (-64 / 31) false)))
                  (Tree.witness (-95 / 192) true)))
              (Tree.witness (-96 / 47) false))
            (Tree.witness (-24 / 11) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-96 / 47) false)
                    (Tree.witness (-5 / 96) false))
                  (Tree.split
                    (Tree.witness (-24 / 11) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-89 / 192) true)
                        (Tree.witness (-32 / 15) false))
                      (Tree.witness (-96 / 43) false))))
                (Tree.split
                  (Tree.witness (-7 / 96) false)
                  (Tree.split
                    (Tree.witness (-23 / 48) true)
                    (Tree.witness (-5 / 64) false))))
              (Tree.witness (-24 / 11) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (-96 / 43) false))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-5 / 64) false)
                      (Tree.witness (-1) true))
                    (Tree.witness (-1) true))
                  (Tree.split
                    (Tree.witness (-192 / 85) false)
                    (Tree.witness (-7 / 64) false))))
              (Tree.witness (-192 / 181) true))))))
    (Tree.split
      (Tree.witness (-2) false)
      (Tree.split
        (Tree.witness (-1) true)
        (Tree.witness (-192 / 91) false))))

private theorem cover2RRRRLLL : Exterior true false true (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 cover2RRRRLLLTree (by decide +kernel)

private def cover2RRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-1) true)
        (Tree.split
          (Tree.witness (-192 / 89) false)
          (Tree.witness (-1) true)))
      (Tree.split
        (Tree.witness (-1) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 89) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (37 / 64) false)
                    (Tree.witness (-64 / 63) true))
                  (Tree.witness (-192 / 85) false)))
              (Tree.witness (-50000000 / 18699419) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (-192 / 85) false))
                (Tree.split
                  (Tree.witness (107 / 192) false)
                  (Tree.split
                    (Tree.witness (5 / 8) false)
                    (Tree.witness (-48 / 43) true))))
              (Tree.witness (-32 / 31) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 83) false)
                      (Tree.witness (-96 / 91) true))
                    (Tree.witness (-192 / 187) true))))
              (Tree.witness (-1) true))
            (Tree.witness (-32 / 31) true)))))
    (Tree.witness (-1) true))

private theorem cover2RRRRLLR : Exterior true false true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 cover2RRRRLLRTree (by decide +kernel)


private theorem cover2RRRRLL : Exterior true false true (⟨(0), (1 / 2), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover2RRRRLLL) (hr.symm ▸ cover2RRRRLLR)

private def cover2RRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-1) true)
                            (Tree.split
                              (Tree.witness (-1) true)
                              (Tree.split
                                (Tree.witness (-64 / 29) false)
                                (Tree.split
                                  (Tree.split
                                    (Tree.witness (-95 / 192) true)
                                    (Tree.witness (-1) true))
                                  (Tree.witness (-1) true)))))
                          (Tree.witness (-1) true))
                        (Tree.witness (-1) true))
                      (Tree.witness (-32 / 31) true))))
                (Tree.witness (-1) true))
              (Tree.witness (-1) true))
            (Tree.witness (-1) true)))
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-3 / 32) false)
                          (Tree.split
                            (Tree.witness (-32 / 31) true)
                            (Tree.witness (-1 / 12) false)))
                        (Tree.split
                          (Tree.witness (-7 / 64) false)
                          (Tree.witness (-1) true)))
                      (Tree.witness (-7 / 96) false)))
                  (Tree.witness (-19 / 192) false))
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-192 / 181) true)
                            (Tree.witness (-19 / 192) false))
                          (Tree.witness (-192 / 187) true))
                        (Tree.witness (-96 / 95) true))
                      (Tree.witness (-192 / 181) true)))))
              (Tree.split
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (-7 / 64) false))
                (Tree.witness (-1) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-3 / 32) false)
                (Tree.witness (-192 / 185) true))
              (Tree.witness (-192 / 185) true)))))
      (Tree.witness (-1) true))
    (Tree.witness (-1) true))

private theorem cover2RRRRLR : Exterior true false true (⟨(1 / 2), (1), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (1), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 cover2RRRRLRTree (by decide +kernel)


private theorem cover2RRRRL : Exterior true false true (⟨(0), (1), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(0), (1 / 2), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(1 / 2), (1), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover2RRRRLL) (hr.symm ▸ cover2RRRRLR)

public theorem cover2RRRRL_checked : Exterior true false true (⟨(0), (1), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := cover2RRRRL
private def cover5LLRRRRLLLLRRRRLLRRLLLLTree : Tree :=
  (Tree.witness (-192 / 83) true)

private theorem cover5LLRRRRLLLLRRRRLLRRLLLL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-5 / 8), (-9 / 16), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-5 / 8), (-9 / 16), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) 2 cover5LLRRRRLLLLRRRRLLRRLLLLTree (by decide +kernel)

private def cover5LLRRRRLLLLRRRRLLRRLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-16 / 7) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-13 / 24) true)
            (Tree.witness (-96 / 41) true))
          (Tree.witness (-37 / 64) true)))
      (Tree.split
        (Tree.witness (-192 / 83) true)
        (Tree.witness (-37 / 64) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-96 / 41) true)
        (Tree.split
          (Tree.split
            (Tree.witness (6) true)
            (Tree.split
              (Tree.witness (-12 / 5) true)
              (Tree.witness (64 / 11) true)))
          (Tree.witness (-64 / 27) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 41) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-64 / 27) true))
          (Tree.witness (-192 / 83) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-12 / 5) true)
                  (Tree.witness (-53 / 96) true))
                (Tree.witness (-107 / 192) true))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 27) true)
                  (Tree.split
                    (Tree.witness (6) true)
                    (Tree.witness (-109 / 192) true)))
                (Tree.split
                  (Tree.witness (-12 / 5) true)
                  (Tree.witness (-9 / 16) true)))
              (Tree.split
                (Tree.witness (192 / 35) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (96 / 17) true)))))
          (Tree.split
            (Tree.witness (-17 / 32) true)
            (Tree.witness (-12 / 5) true))))))

private theorem cover5LLRRRRLLLLRRRRLLRRLLLRLL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-9 / 16), (-1 / 2), (3 / 8), (7 / 16), (1 / 4), (5 / 16), (0), (1 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-9 / 16), (-1 / 2), (3 / 8), (7 / 16), (1 / 4), (5 / 16), (0), (1 / 8)⟩ : Box) 4 cover5LLRRRRLLLLRRRRLLRRLLLRLLTree (by decide +kernel)

private def cover5LLRRRRLLLLRRRRLLRRLLLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-12 / 5) true)
    (Tree.split
      (Tree.witness (-192 / 79) true)
      (Tree.split
        (Tree.witness (-64 / 27) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-12 / 5) true)
                (Tree.split
                  (Tree.witness (-64 / 27) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-107 / 192) true)
                      (Tree.split
                        (Tree.witness (-7 / 12) true)
                        (Tree.split
                          (Tree.witness (-192 / 79) true)
                          (Tree.witness (-9 / 16) true))))
                    (Tree.witness (-37 / 64) true))))
              (Tree.split
                (Tree.split
                  (Tree.witness (-12 / 5) true)
                  (Tree.witness (192 / 35) true))
                (Tree.split
                  (Tree.witness (-192 / 79) true)
                  (Tree.split
                    (Tree.witness (96 / 17) true)
                    (Tree.witness (-192 / 79) true)))))
            (Tree.split
              (Tree.witness (-192 / 79) true)
              (Tree.split
                (Tree.witness (-192 / 79) true)
                (Tree.split
                  (Tree.witness (-12 / 5) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-192 / 79) true)
                          (Tree.witness (11 / 64) false))
                        (Tree.witness (96 / 17) true))
                      (Tree.split
                        (Tree.witness (1 / 6) false)
                        (Tree.split
                          (Tree.witness (-32 / 13) true)
                          (Tree.witness (11 / 64) false))))
                    (Tree.witness (-12 / 5) true))))))
          (Tree.witness (-64 / 27) true)))))

private theorem cover5LLRRRRLLLLRRRRLLRRLLLRLR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-9 / 16), (-1 / 2), (3 / 8), (7 / 16), (5 / 16), (3 / 8), (0), (1 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-9 / 16), (-1 / 2), (3 / 8), (7 / 16), (5 / 16), (3 / 8), (0), (1 / 8)⟩ : Box) 4 cover5LLRRRRLLLLRRRRLLRRLLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRLLLLRRRRLLRRLLLRL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-9 / 16), (-1 / 2), (3 / 8), (7 / 16), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-9 / 16), (-1 / 2), (3 / 8), (7 / 16), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) 3 = (⟨(-1 / 4), (-3 / 16), (-9 / 16), (-1 / 2), (3 / 8), (7 / 16), (1 / 4), (5 / 16), (0), (1 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-9 / 16), (-1 / 2), (3 / 8), (7 / 16), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) 3 = (⟨(-1 / 4), (-3 / 16), (-9 / 16), (-1 / 2), (3 / 8), (7 / 16), (5 / 16), (3 / 8), (0), (1 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-9 / 16), (-1 / 2), (3 / 8), (7 / 16), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRLLLLRRRRLLRRLLLRLL) (hr.symm ▸ cover5LLRRRRLLLLRRRRLLRRLLLRLR)

private def cover5LLRRRRLLLLRRRRLLRRLLLRRTree : Tree :=
  (Tree.witness (-96 / 41) true)

private theorem cover5LLRRRRLLLLRRRRLLRRLLLRR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-9 / 16), (-1 / 2), (7 / 16), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-9 / 16), (-1 / 2), (7 / 16), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) 3 cover5LLRRRRLLLLRRRRLLRRLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRLLLLRRRRLLRRLLLR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-9 / 16), (-1 / 2), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-9 / 16), (-1 / 2), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) 2 = (⟨(-1 / 4), (-3 / 16), (-9 / 16), (-1 / 2), (3 / 8), (7 / 16), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-9 / 16), (-1 / 2), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) 2 = (⟨(-1 / 4), (-3 / 16), (-9 / 16), (-1 / 2), (7 / 16), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-9 / 16), (-1 / 2), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRLLLLRRRRLLRRLLLRL) (hr.symm ▸ cover5LLRRRRLLLLRRRRLLRRLLLRR)


private theorem cover5LLRRRRLLLLRRRRLLRRLLL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) 1 = (⟨(-1 / 4), (-3 / 16), (-5 / 8), (-9 / 16), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) 1 = (⟨(-1 / 4), (-3 / 16), (-9 / 16), (-1 / 2), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRLLLLRRRRLLRRLLLL) (hr.symm ▸ cover5LLRRRRLLLLRRRRLLRRLLLR)

private def cover5LLRRRRLLLLRRRRLLRRLLRLTree : Tree :=
  (Tree.witness (-64 / 27) true)

private theorem cover5LLRRRRLLLLRRRRLLRRLLRL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-5 / 8), (-9 / 16), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-5 / 8), (-9 / 16), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) 2 cover5LLRRRRLLLLRRRRLLRRLLRLTree (by decide +kernel)

private def cover5LLRRRRLLLLRRRRLLRRLLRRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-37 / 64) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-103 / 192) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-64 / 27) true)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-96 / 41) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-55 / 96) true)
              (Tree.witness (-65 / 192) true))
            (Tree.split
              (Tree.witness (-109 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-55 / 192) true)
                  (Tree.split
                    (Tree.witness (64 / 11) true)
                    (Tree.witness (-107 / 192) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-9 / 32) true)
                    (Tree.witness (-107 / 192) true))
                  (Tree.witness (-35 / 64) true)))))
          (Tree.witness (-9 / 16) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-25 / 48) true)
            (Tree.split
              (Tree.witness (-55 / 96) true)
              (Tree.split
                (Tree.witness (-19 / 64) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-107 / 192) true)))))
          (Tree.witness (-109 / 192) true))
        (Tree.witness (-53 / 96) true))))

private theorem cover5LLRRRRLLLLRRRRLLRRLLRRLL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-9 / 16), (-1 / 2), (3 / 8), (7 / 16), (1 / 4), (5 / 16), (0), (1 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-9 / 16), (-1 / 2), (3 / 8), (7 / 16), (1 / 4), (5 / 16), (0), (1 / 8)⟩ : Box) 4 cover5LLRRRRLLLLRRRRLLRRLLRRLLTree (by decide +kernel)

private def cover5LLRRRRLLLLRRRRLLRRLLRRLRLTree : Tree :=
  (Tree.witness (-9 / 16) true)

private theorem cover5LLRRRRLLLLRRRRLLRRLLRRLRL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-9 / 16), (-1 / 2), (3 / 8), (7 / 16), (5 / 16), (3 / 8), (0), (1 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-9 / 16), (-1 / 2), (3 / 8), (7 / 16), (5 / 16), (3 / 8), (0), (1 / 16)⟩ : Box) 0 cover5LLRRRRLLLLRRRRLLRRLLRRLRLTree (by decide +kernel)

private def cover5LLRRRRLLLLRRRRLLRRLLRRLRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-12 / 5) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-12 / 5) true)
              (Tree.witness (-37 / 64) true))
            (Tree.witness (-37 / 64) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-12 / 5) true)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.split
                          (Tree.witness (96 / 17) true)
                          (Tree.witness (-109 / 192) true))))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-12 / 5) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-12 / 5) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 17) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 35) true)
                      (Tree.witness (1 / 6) false))
                    (Tree.witness (192 / 35) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-37 / 64) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-55 / 96) true)
                    (Tree.split
                      (Tree.witness (-192 / 79) true)
                      (Tree.split
                        (Tree.witness (-12 / 5) true)
                        (Tree.witness (-109 / 192) true)))))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-35 / 64) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (1 / 6) false))
                (Tree.witness (-192 / 79) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-55 / 96) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (1 / 6) false))
                (Tree.witness (-109 / 192) true)))))
        (Tree.split
          (Tree.witness (31 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 79) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (31 / 192) false)
                    (Tree.split
                      (Tree.witness (192 / 35) true)
                      (Tree.witness (31 / 192) false)))
                  (Tree.witness (31 / 192) false))
                (Tree.witness (-32 / 13) true)))
            (Tree.witness (31 / 192) false))))
      (Tree.split
        (Tree.split
          (Tree.witness (-19 / 32) true)
          (Tree.split
            (Tree.witness (-12 / 5) true)
            (Tree.witness (-55 / 96) true)))
        (Tree.witness (-12 / 5) true))))

private theorem cover5LLRRRRLLLLRRRRLLRRLLRRLRRL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-9 / 16), (-1 / 2), (3 / 8), (7 / 16), (5 / 16), (3 / 8), (1 / 16), (1 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-9 / 16), (-1 / 2), (3 / 8), (7 / 16), (5 / 16), (3 / 8), (1 / 16), (1 / 8)⟩ : Box) 1 cover5LLRRRRLLLLRRRRLLRRLLRRLRRLTree (by decide +kernel)

private def cover5LLRRRRLLLLRRRRLLRRLLRRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (1 / 6) false)
      (Tree.witness (-96 / 41) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 6) false)
              (Tree.witness (-9 / 16) true))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (-7 / 12) true)))

private theorem cover5LLRRRRLLLLRRRRLLRRLLRRLRRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-9 / 16), (-1 / 2), (3 / 8), (7 / 16), (5 / 16), (3 / 8), (1 / 16), (1 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-9 / 16), (-1 / 2), (3 / 8), (7 / 16), (5 / 16), (3 / 8), (1 / 16), (1 / 8)⟩ : Box) 1 cover5LLRRRRLLLLRRRRLLRRLLRRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRLLLLRRRRLLRRLLRRLRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-9 / 16), (-1 / 2), (3 / 8), (7 / 16), (5 / 16), (3 / 8), (1 / 16), (1 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-9 / 16), (-1 / 2), (3 / 8), (7 / 16), (5 / 16), (3 / 8), (1 / 16), (1 / 8)⟩ : Box) 0 = (⟨(-3 / 16), (-5 / 32), (-9 / 16), (-1 / 2), (3 / 8), (7 / 16), (5 / 16), (3 / 8), (1 / 16), (1 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-9 / 16), (-1 / 2), (3 / 8), (7 / 16), (5 / 16), (3 / 8), (1 / 16), (1 / 8)⟩ : Box) 0 = (⟨(-5 / 32), (-1 / 8), (-9 / 16), (-1 / 2), (3 / 8), (7 / 16), (5 / 16), (3 / 8), (1 / 16), (1 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-9 / 16), (-1 / 2), (3 / 8), (7 / 16), (5 / 16), (3 / 8), (1 / 16), (1 / 8)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRLLLLRRRRLLRRLLRRLRRL) (hr.symm ▸ cover5LLRRRRLLLLRRRRLLRRLLRRLRRR)


private theorem cover5LLRRRRLLLLRRRRLLRRLLRRLR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-9 / 16), (-1 / 2), (3 / 8), (7 / 16), (5 / 16), (3 / 8), (0), (1 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-9 / 16), (-1 / 2), (3 / 8), (7 / 16), (5 / 16), (3 / 8), (0), (1 / 8)⟩ : Box) 4 = (⟨(-3 / 16), (-1 / 8), (-9 / 16), (-1 / 2), (3 / 8), (7 / 16), (5 / 16), (3 / 8), (0), (1 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-9 / 16), (-1 / 2), (3 / 8), (7 / 16), (5 / 16), (3 / 8), (0), (1 / 8)⟩ : Box) 4 = (⟨(-3 / 16), (-1 / 8), (-9 / 16), (-1 / 2), (3 / 8), (7 / 16), (5 / 16), (3 / 8), (1 / 16), (1 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-9 / 16), (-1 / 2), (3 / 8), (7 / 16), (5 / 16), (3 / 8), (0), (1 / 8)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRLLLLRRRRLLRRLLRRLRL) (hr.symm ▸ cover5LLRRRRLLLLRRRRLLRRLLRRLRR)


private theorem cover5LLRRRRLLLLRRRRLLRRLLRRL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-9 / 16), (-1 / 2), (3 / 8), (7 / 16), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-9 / 16), (-1 / 2), (3 / 8), (7 / 16), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) 3 = (⟨(-3 / 16), (-1 / 8), (-9 / 16), (-1 / 2), (3 / 8), (7 / 16), (1 / 4), (5 / 16), (0), (1 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-9 / 16), (-1 / 2), (3 / 8), (7 / 16), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) 3 = (⟨(-3 / 16), (-1 / 8), (-9 / 16), (-1 / 2), (3 / 8), (7 / 16), (5 / 16), (3 / 8), (0), (1 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-9 / 16), (-1 / 2), (3 / 8), (7 / 16), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRLLLLRRRRLLRRLLRRLL) (hr.symm ▸ cover5LLRRRRLLLLRRRRLLRRLLRRLR)

private def cover5LLRRRRLLLLRRRRLLRRLLRRRTree : Tree :=
  (Tree.split
    (Tree.witness (-55 / 96) true)
    (Tree.witness (-64 / 27) true))

private theorem cover5LLRRRRLLLLRRRRLLRRLLRRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-9 / 16), (-1 / 2), (7 / 16), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-9 / 16), (-1 / 2), (7 / 16), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) 3 cover5LLRRRRLLLLRRRRLLRRLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRLLLLRRRRLLRRLLRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-9 / 16), (-1 / 2), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-9 / 16), (-1 / 2), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) 2 = (⟨(-3 / 16), (-1 / 8), (-9 / 16), (-1 / 2), (3 / 8), (7 / 16), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-9 / 16), (-1 / 2), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) 2 = (⟨(-3 / 16), (-1 / 8), (-9 / 16), (-1 / 2), (7 / 16), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-9 / 16), (-1 / 2), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRLLLLRRRRLLRRLLRRL) (hr.symm ▸ cover5LLRRRRLLLLRRRRLLRRLLRRR)


private theorem cover5LLRRRRLLLLRRRRLLRRLLR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) 1 = (⟨(-3 / 16), (-1 / 8), (-5 / 8), (-9 / 16), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) 1 = (⟨(-3 / 16), (-1 / 8), (-9 / 16), (-1 / 2), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRLLLLRRRRLLRRLLRL) (hr.symm ▸ cover5LLRRRRLLLLRRRRLLRRLLRR)


private theorem cover5LLRRRRLLLLRRRRLLRRLL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) 0 = (⟨(-1 / 4), (-3 / 16), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) 0 = (⟨(-3 / 16), (-1 / 8), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRLLLLRRRRLLRRLLL) (hr.symm ▸ cover5LLRRRRLLLLRRRRLLRRLLR)

private def cover5LLRRRRLLLLRRRRLLRRLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-32 / 13) true)))))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.witness (-67 / 192) true)
        (Tree.witness (-192 / 77) true))))

private theorem cover5LLRRRRLLLLRRRRLLRRLRL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4)⟩ : Box) 1 cover5LLRRRRLLLLRRRRLLRRLRLTree (by decide +kernel)

private def cover5LLRRRRLLLLRRRRLLRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.witness (-192 / 79) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.split
                            (Tree.witness (-1638027 / 6250000) true)
                            (Tree.split
                              (Tree.witness (31 / 192) false)
                              (Tree.witness (-1638027 / 6250000) true))))))
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.split
                  (Tree.witness (-59 / 192) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 79) true)
                      (Tree.split
                        (Tree.witness (-12 / 5) true)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-13 / 48) true)
                            (Tree.witness (-32 / 13) true))
                          (Tree.witness (-12 / 5) true))))
                    (Tree.witness (-1638027 / 6250000) true)))))
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-32 / 13) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-19 / 64) true)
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
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-29 / 96) true)
                      (Tree.witness (-107 / 192) true))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-192 / 79) true)
                        (Tree.split
                          (Tree.split
                            (Tree.split
                              (Tree.witness (-7 / 12) true)
                              (Tree.witness (-1638027 / 6250000) true))
                            (Tree.witness (31 / 192) false))
                          (Tree.witness (-55 / 96) true)))
                      (Tree.split
                        (Tree.witness (-192 / 79) true)
                        (Tree.witness (-109 / 192) true)))
                    (Tree.witness (-1638027 / 6250000) true))))))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.witness (-43 / 96) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 79) true)
            (Tree.split
              (Tree.witness (-64 / 27) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-101 / 192) true)
                  (Tree.witness (-32 / 13) true))
                (Tree.witness (-55 / 96) true))))
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRLLLLRRRRLLRRLRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4)⟩ : Box) 1 cover5LLRRRRLLLLRRRRLLRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRLLLLRRRRLLRRLR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4)⟩ : Box) 0 = (⟨(-1 / 4), (-3 / 16), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4)⟩ : Box) 0 = (⟨(-3 / 16), (-1 / 8), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRLLLLRRRRLLRRLRL) (hr.symm ▸ cover5LLRRRRLLLLRRRRLLRRLRR)


private theorem cover5LLRRRRLLLLRRRRLLRRL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 4)⟩ : Box) 4 = (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 4)⟩ : Box) 4 = (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRLLLLRRRRLLRRLL) (hr.symm ▸ cover5LLRRRRLLLLRRRRLLRRLR)

private def cover5LLRRRRLLLLRRRRLLRRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-32 / 13) true)
    (Tree.split
      (Tree.witness (-64 / 27) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-12 / 5) true)
                (Tree.split
                  (Tree.witness (31 / 192) false)
                  (Tree.witness (-12 / 5) true)))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-12 / 5) true))))

private theorem cover5LLRRRRLLLLRRRRLLRRRL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) 0 cover5LLRRRRLLLLRRRRLLRRRLTree (by decide +kernel)

private def cover5LLRRRRLLLLRRRRLLRRRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-192 / 79) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 77) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-49 / 192) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1 / 4) true)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.split
                          (Tree.witness (-49 / 192) true)
                          (Tree.witness (-192 / 79) true))))
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-192 / 79) true))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-32 / 13) true)
            (Tree.split
              (Tree.witness (-49 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (1 / 6) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-47 / 192) true))
                (Tree.witness (-32 / 13) true))))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.witness (-32 / 13) true)))

private theorem cover5LLRRRRLLLLRRRRLLRRRRL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 1 cover5LLRRRRLLLLRRRRLLRRRRLTree (by decide +kernel)

private def cover5LLRRRRLLLLRRRRLLRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-25 / 96) true)
        (Tree.witness (-1 / 4) true))
      (Tree.witness (-50000000 / 18699419) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 77) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.split
                          (Tree.witness (-49 / 192) true)
                          (Tree.witness (-192 / 77) true)))
                      (Tree.witness (31 / 192) false))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 79) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-192 / 77) true))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-49 / 192) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-192 / 79) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (31 / 192) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (31 / 192) false)))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-32 / 13) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-192 / 77) true)))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 79) true)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (-48 / 19) true))))

private theorem cover5LLRRRRLLLLRRRRLLRRRRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 1 cover5LLRRRRLLLLRRRRLLRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRLLLLRRRRLLRRRR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 0 = (⟨(-1 / 4), (-3 / 16), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 0 = (⟨(-3 / 16), (-1 / 8), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRLLLLRRRRLLRRRRL) (hr.symm ▸ cover5LLRRRRLLLLRRRRLLRRRRR)


private theorem cover5LLRRRRLLLLRRRRLLRRR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (0), (1 / 4)⟩ : Box) 4 = (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (0), (1 / 4)⟩ : Box) 4 = (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (0), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRLLLLRRRRLLRRRL) (hr.symm ▸ cover5LLRRRRLLLLRRRRLLRRRR)


private theorem cover5LLRRRRLLLLRRRRLLRR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 3 = (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 3 = (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (0), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRLLLLRRRRLLRRL) (hr.symm ▸ cover5LLRRRRLLLLRRRRLLRRR)

public theorem cover5LLRRRRLLLLRRRRLLRR_checked : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := cover5LLRRRRLLLLRRRRLLRR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (25000000 / 5300587) true)))))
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
                      (Tree.witness (-50000000 / 38852541) false)
                      (Tree.witness (25000000 / 5300587) true)))))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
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
                                (Tree.witness (-50000000 / 38852541) false)
                                (Tree.witness (25000000 / 5300587) true))))
                          (Tree.witness (25000000 / 5300587) true)))
                      (Tree.witness (25000000 / 5300587) true))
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
                                  (Tree.witness (-1638027 / 6250000) true)
                                  (Tree.split
                                    (Tree.witness (-1638027 / 6250000) true)
                                    (Tree.witness (25000000 / 5300587) true)))
                                (Tree.witness (25000000 / 5300587) true)))
                            (Tree.split
                              (Tree.split
                                (Tree.witness (-50000000 / 38852541) false)
                                (Tree.witness (-1638027 / 6250000) true))
                              (Tree.split
                                (Tree.witness (-50000000 / 38852541) false)
                                (Tree.witness (-1638027 / 6250000) true))))
                          (Tree.split
                            (Tree.witness (25000000 / 5300587) true)
                            (Tree.split
                              (Tree.witness (25000000 / 5300587) true)
                              (Tree.split
                                (Tree.witness (-50000000 / 38852541) false)
                                (Tree.witness (25000000 / 5300587) true))))))
                      (Tree.witness (-1638027 / 6250000) true))))))
            (Tree.witness (-1638027 / 6250000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRRTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRR_checked : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLLLTree : Tree :=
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
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-50000000 / 38852541) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-50000000 / 38852541) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.witness (-50000000 / 38852541) false)))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (-192 / 149) false))
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.witness (-60607241 / 100000000) true))))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 149) false)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-60607241 / 100000000) true)
                            (Tree.witness (25000000 / 5300587) true))
                          (Tree.split
                            (Tree.witness (-192 / 149) false)
                            (Tree.witness (-1638027 / 6250000) true)))
                        (Tree.witness (-50000000 / 38852541) false))))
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
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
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
                        (Tree.witness (-50000000 / 38852541) false))))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-50000000 / 38852541) false))))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLLL : Exterior false true false (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-789 / 2048), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-789 / 2048), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLLRLLTree : Tree :=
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
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true)))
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
                  (Tree.witness (-192 / 149) false)
                  (Tree.witness (25000000 / 5300587) true))))))
        (Tree.witness (25000000 / 5300587) true)))
    (Tree.witness (25000000 / 5300587) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLLRLL : Exterior false true false (⟨(-23 / 128), (-367 / 2048), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (295 / 512), (1181 / 2048), (131 / 512), (263 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-367 / 2048), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (295 / 512), (1181 / 2048), (131 / 512), (263 / 1024)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-50000000 / 38852541) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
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
                    (Tree.witness (-50000000 / 38852541) false))))
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-50000000 / 38852541) false)
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.witness (-192 / 149) false))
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
                        (Tree.witness (-50000000 / 38852541) false)
                        (Tree.witness (25000000 / 5300587) true))))))))
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (-192 / 149) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLLRLR : Exterior false true false (⟨(-23 / 128), (-367 / 2048), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (1181 / 2048), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-367 / 2048), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (1181 / 2048), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLLRL : Exterior false true false (⟨(-23 / 128), (-367 / 2048), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-367 / 2048), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 3 = (⟨(-23 / 128), (-367 / 2048), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (295 / 512), (1181 / 2048), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-367 / 2048), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 3 = (⟨(-23 / 128), (-367 / 2048), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (1181 / 2048), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-367 / 2048), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-50000000 / 38852541) false)))))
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
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-50000000 / 38852541) false))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLLRR : Exterior false true false (⟨(-23 / 128), (-367 / 2048), (-789 / 2048), (-197 / 512), (1051 / 2048), (263 / 512), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-367 / 2048), (-789 / 2048), (-197 / 512), (1051 / 2048), (263 / 512), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLLR : Exterior false true false (⟨(-23 / 128), (-367 / 2048), (-789 / 2048), (-197 / 512), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-367 / 2048), (-789 / 2048), (-197 / 512), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 2 = (⟨(-23 / 128), (-367 / 2048), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-367 / 2048), (-789 / 2048), (-197 / 512), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 2 = (⟨(-23 / 128), (-367 / 2048), (-789 / 2048), (-197 / 512), (1051 / 2048), (263 / 512), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-367 / 2048), (-789 / 2048), (-197 / 512), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLL : Exterior false true false (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 1 = (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-789 / 2048), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 1 = (⟨(-23 / 128), (-367 / 2048), (-789 / 2048), (-197 / 512), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.split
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
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.split
                      (Tree.witness (-50000000 / 38852541) false)
                      (Tree.witness (-1638027 / 6250000) true))))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-1638027 / 6250000) true)))
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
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
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-60607241 / 100000000) true)))))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-60607241 / 100000000) true))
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
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLRLLLL : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (525 / 1024), (1051 / 2048), (295 / 512), (1181 / 2048), (131 / 512), (525 / 2048)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (525 / 1024), (1051 / 2048), (295 / 512), (1181 / 2048), (131 / 512), (525 / 2048)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLRLLLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLRLLLR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (525 / 1024), (1051 / 2048), (295 / 512), (1181 / 2048), (525 / 2048), (263 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (525 / 1024), (1051 / 2048), (295 / 512), (1181 / 2048), (525 / 2048), (263 / 1024)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLRLLL : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (525 / 1024), (1051 / 2048), (295 / 512), (1181 / 2048), (131 / 512), (263 / 1024)⟩ : Box) := by
  have hl : left (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (525 / 1024), (1051 / 2048), (295 / 512), (1181 / 2048), (131 / 512), (263 / 1024)⟩ : Box) 4 = (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (525 / 1024), (1051 / 2048), (295 / 512), (1181 / 2048), (131 / 512), (525 / 2048)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (525 / 1024), (1051 / 2048), (295 / 512), (1181 / 2048), (131 / 512), (263 / 1024)⟩ : Box) 4 = (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (525 / 1024), (1051 / 2048), (295 / 512), (1181 / 2048), (525 / 2048), (263 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (525 / 1024), (1051 / 2048), (295 / 512), (1181 / 2048), (131 / 512), (263 / 1024)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLRLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLRLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-192 / 149) false))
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
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-60607241 / 100000000) true))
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
                    (Tree.witness (5 / 32) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-50000000 / 38852541) false)))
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
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-1638027 / 6250000) true)))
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
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLRLLRLL : Exterior false true false (⟨(-367 / 2048), (-733 / 4096), (-395 / 1024), (-789 / 2048), (525 / 1024), (1051 / 2048), (1181 / 2048), (591 / 1024), (131 / 512), (525 / 2048)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-733 / 4096), (-395 / 1024), (-789 / 2048), (525 / 1024), (1051 / 2048), (1181 / 2048), (591 / 1024), (131 / 512), (525 / 2048)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLRLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLRLLRLRTree : Tree :=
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
          (Tree.witness (15679283 / 100000000) false)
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
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLRLLRLR : Exterior false true false (⟨(-733 / 4096), (-183 / 1024), (-395 / 1024), (-789 / 2048), (525 / 1024), (1051 / 2048), (1181 / 2048), (591 / 1024), (131 / 512), (525 / 2048)⟩ : Box) :=
  check_sound false true false (⟨(-733 / 4096), (-183 / 1024), (-395 / 1024), (-789 / 2048), (525 / 1024), (1051 / 2048), (1181 / 2048), (591 / 1024), (131 / 512), (525 / 2048)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLRLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLRLLRL : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (525 / 1024), (1051 / 2048), (1181 / 2048), (591 / 1024), (131 / 512), (525 / 2048)⟩ : Box) := by
  have hl : left (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (525 / 1024), (1051 / 2048), (1181 / 2048), (591 / 1024), (131 / 512), (525 / 2048)⟩ : Box) 0 = (⟨(-367 / 2048), (-733 / 4096), (-395 / 1024), (-789 / 2048), (525 / 1024), (1051 / 2048), (1181 / 2048), (591 / 1024), (131 / 512), (525 / 2048)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (525 / 1024), (1051 / 2048), (1181 / 2048), (591 / 1024), (131 / 512), (525 / 2048)⟩ : Box) 0 = (⟨(-733 / 4096), (-183 / 1024), (-395 / 1024), (-789 / 2048), (525 / 1024), (1051 / 2048), (1181 / 2048), (591 / 1024), (131 / 512), (525 / 2048)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (525 / 1024), (1051 / 2048), (1181 / 2048), (591 / 1024), (131 / 512), (525 / 2048)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLRLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLRLLRRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLRLLRR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (525 / 1024), (1051 / 2048), (1181 / 2048), (591 / 1024), (525 / 2048), (263 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (525 / 1024), (1051 / 2048), (1181 / 2048), (591 / 1024), (525 / 2048), (263 / 1024)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLRLLR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (525 / 1024), (1051 / 2048), (1181 / 2048), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) := by
  have hl : left (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (525 / 1024), (1051 / 2048), (1181 / 2048), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 4 = (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (525 / 1024), (1051 / 2048), (1181 / 2048), (591 / 1024), (131 / 512), (525 / 2048)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (525 / 1024), (1051 / 2048), (1181 / 2048), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 4 = (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (525 / 1024), (1051 / 2048), (1181 / 2048), (591 / 1024), (525 / 2048), (263 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (525 / 1024), (1051 / 2048), (1181 / 2048), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLRLL : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (525 / 1024), (1051 / 2048), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) := by
  have hl : left (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (525 / 1024), (1051 / 2048), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 3 = (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (525 / 1024), (1051 / 2048), (295 / 512), (1181 / 2048), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (525 / 1024), (1051 / 2048), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 3 = (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (525 / 1024), (1051 / 2048), (1181 / 2048), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (525 / 1024), (1051 / 2048), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 149) false)
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true)))))))
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-1638027 / 6250000) true))))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLRLR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (1051 / 2048), (263 / 512), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (1051 / 2048), (263 / 512), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLRL : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) := by
  have hl : left (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 2 = (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (525 / 1024), (1051 / 2048), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 2 = (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (1051 / 2048), (263 / 512), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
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
                  (Tree.witness (25000000 / 5300587) true)))))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLRRLL : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (295 / 512), (1181 / 2048), (131 / 512), (263 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (295 / 512), (1181 / 2048), (131 / 512), (263 / 1024)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLRRLRLLLLTree : Tree :=
  (Tree.split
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
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-60607241 / 100000000) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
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
                      (Tree.witness (-50000000 / 38852541) false)))
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true)))))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true)))))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLRRLRLLLL : Exterior false true false (⟨(-367 / 2048), (-733 / 4096), (-789 / 2048), (-1577 / 4096), (525 / 1024), (2101 / 4096), (1181 / 2048), (591 / 1024), (131 / 512), (525 / 2048)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-733 / 4096), (-789 / 2048), (-1577 / 4096), (525 / 1024), (2101 / 4096), (1181 / 2048), (591 / 1024), (131 / 512), (525 / 2048)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLRRLRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLRRLRLLLRTree : Tree :=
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
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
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
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-192 / 149) false))
            (Tree.witness (-50000000 / 38852541) false)))
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLRRLRLLLR : Exterior false true false (⟨(-367 / 2048), (-733 / 4096), (-789 / 2048), (-1577 / 4096), (2101 / 4096), (1051 / 2048), (1181 / 2048), (591 / 1024), (131 / 512), (525 / 2048)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-733 / 4096), (-789 / 2048), (-1577 / 4096), (2101 / 4096), (1051 / 2048), (1181 / 2048), (591 / 1024), (131 / 512), (525 / 2048)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLRRLRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLRRLRLLL : Exterior false true false (⟨(-367 / 2048), (-733 / 4096), (-789 / 2048), (-1577 / 4096), (525 / 1024), (1051 / 2048), (1181 / 2048), (591 / 1024), (131 / 512), (525 / 2048)⟩ : Box) := by
  have hl : left (⟨(-367 / 2048), (-733 / 4096), (-789 / 2048), (-1577 / 4096), (525 / 1024), (1051 / 2048), (1181 / 2048), (591 / 1024), (131 / 512), (525 / 2048)⟩ : Box) 2 = (⟨(-367 / 2048), (-733 / 4096), (-789 / 2048), (-1577 / 4096), (525 / 1024), (2101 / 4096), (1181 / 2048), (591 / 1024), (131 / 512), (525 / 2048)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-367 / 2048), (-733 / 4096), (-789 / 2048), (-1577 / 4096), (525 / 1024), (1051 / 2048), (1181 / 2048), (591 / 1024), (131 / 512), (525 / 2048)⟩ : Box) 2 = (⟨(-367 / 2048), (-733 / 4096), (-789 / 2048), (-1577 / 4096), (2101 / 4096), (1051 / 2048), (1181 / 2048), (591 / 1024), (131 / 512), (525 / 2048)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-367 / 2048), (-733 / 4096), (-789 / 2048), (-1577 / 4096), (525 / 1024), (1051 / 2048), (1181 / 2048), (591 / 1024), (131 / 512), (525 / 2048)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLRRLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLRRLRLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLRRLRLLRTree : Tree :=
  (Tree.split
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
            (Tree.witness (25000000 / 5300587) true)))))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLRRLRLLR : Exterior false true false (⟨(-367 / 2048), (-733 / 4096), (-1577 / 4096), (-197 / 512), (525 / 1024), (1051 / 2048), (1181 / 2048), (591 / 1024), (131 / 512), (525 / 2048)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-733 / 4096), (-1577 / 4096), (-197 / 512), (525 / 1024), (1051 / 2048), (1181 / 2048), (591 / 1024), (131 / 512), (525 / 2048)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLRRLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLRRLRLL : Exterior false true false (⟨(-367 / 2048), (-733 / 4096), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (1181 / 2048), (591 / 1024), (131 / 512), (525 / 2048)⟩ : Box) := by
  have hl : left (⟨(-367 / 2048), (-733 / 4096), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (1181 / 2048), (591 / 1024), (131 / 512), (525 / 2048)⟩ : Box) 1 = (⟨(-367 / 2048), (-733 / 4096), (-789 / 2048), (-1577 / 4096), (525 / 1024), (1051 / 2048), (1181 / 2048), (591 / 1024), (131 / 512), (525 / 2048)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-367 / 2048), (-733 / 4096), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (1181 / 2048), (591 / 1024), (131 / 512), (525 / 2048)⟩ : Box) 1 = (⟨(-367 / 2048), (-733 / 4096), (-1577 / 4096), (-197 / 512), (525 / 1024), (1051 / 2048), (1181 / 2048), (591 / 1024), (131 / 512), (525 / 2048)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-367 / 2048), (-733 / 4096), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (1181 / 2048), (591 / 1024), (131 / 512), (525 / 2048)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLRRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLRRLRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLRRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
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
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLRRLRLR : Exterior false true false (⟨(-733 / 4096), (-183 / 1024), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (1181 / 2048), (591 / 1024), (131 / 512), (525 / 2048)⟩ : Box) :=
  check_sound false true false (⟨(-733 / 4096), (-183 / 1024), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (1181 / 2048), (591 / 1024), (131 / 512), (525 / 2048)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLRRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLRRLRL : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (1181 / 2048), (591 / 1024), (131 / 512), (525 / 2048)⟩ : Box) := by
  have hl : left (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (1181 / 2048), (591 / 1024), (131 / 512), (525 / 2048)⟩ : Box) 0 = (⟨(-367 / 2048), (-733 / 4096), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (1181 / 2048), (591 / 1024), (131 / 512), (525 / 2048)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (1181 / 2048), (591 / 1024), (131 / 512), (525 / 2048)⟩ : Box) 0 = (⟨(-733 / 4096), (-183 / 1024), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (1181 / 2048), (591 / 1024), (131 / 512), (525 / 2048)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (1181 / 2048), (591 / 1024), (131 / 512), (525 / 2048)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLRRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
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
                      (Tree.witness (-50000000 / 38852541) false)
                      (Tree.witness (25000000 / 5300587) true))))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (25000000 / 5300587) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (-1638027 / 6250000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLRRLRR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (1181 / 2048), (591 / 1024), (525 / 2048), (263 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (1181 / 2048), (591 / 1024), (525 / 2048), (263 / 1024)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLRRLR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (1181 / 2048), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) := by
  have hl : left (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (1181 / 2048), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 4 = (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (1181 / 2048), (591 / 1024), (131 / 512), (525 / 2048)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (1181 / 2048), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 4 = (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (1181 / 2048), (591 / 1024), (525 / 2048), (263 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (1181 / 2048), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLRRL : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) := by
  have hl : left (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 3 = (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (295 / 512), (1181 / 2048), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 3 = (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (1181 / 2048), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLRRRTree : Tree :=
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
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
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
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-192 / 149) false))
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
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-60607241 / 100000000) true))))))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-50000000 / 38852541) false))))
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

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLRRR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (1051 / 2048), (263 / 512), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (1051 / 2048), (263 / 512), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLRR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) := by
  have hl : left (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 2 = (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (525 / 1024), (1051 / 2048), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 2 = (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (1051 / 2048), (263 / 512), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) := by
  have hl : left (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 1 = (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 1 = (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 0 = (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 0 = (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (263 / 1024), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (263 / 1024), (33 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (131 / 512), (33 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (131 / 512), (33 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (131 / 512), (33 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRLR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRL_checked : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (131 / 512), (33 / 128)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRRL
private def cover5RLRRRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-13 / 24) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-17 / 32) true)
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.split
                              (Tree.split
                                (Tree.witness (-103 / 192) true)
                                (Tree.split
                                  (Tree.witness (15679283 / 100000000) false)
                                  (Tree.witness (-3 / 8) true)))
                              (Tree.witness (-115 / 192) true))
                            (Tree.witness (-7 / 12) true))
                          (Tree.witness (7 / 64) false))
                        (Tree.witness (-7 / 16) true)))
                    (Tree.witness (-9 / 16) true))
                  (Tree.witness (-101 / 192) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-53 / 96) true)
                      (Tree.witness (3 / 32) false))
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-29 / 48) true)))))
          (Tree.witness (-7 / 12) true))
        (Tree.witness (-37 / 64) true))
      (Tree.split
        (Tree.split
          (Tree.witness (3 / 32) false)
          (Tree.witness (-115 / 192) true))
        (Tree.witness (-113 / 192) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-15 / 32) true)
        (Tree.witness (-17 / 32) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-25 / 48) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-25 / 48) true)
                      (Tree.split
                        (Tree.witness (11 / 192) false)
                        (Tree.witness (-89 / 192) true)))
                    (Tree.witness (-35 / 64) true))
                  (Tree.witness (3 / 64) false))
                (Tree.witness (1 / 24) false))
              (Tree.witness (-11 / 24) true)))
          (Tree.witness (-109 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-107 / 192) true)
            (Tree.split
              (Tree.witness (7 / 192) false)
              (Tree.split
                (Tree.witness (-109 / 192) true)
                (Tree.witness (1 / 192) false))))
          (Tree.witness (-115 / 192) true)))))

private theorem cover5RLRRRLRRL : Exterior false true false (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1)⟩ : Box) 4 cover5RLRRRLRRLTree (by decide +kernel)

public theorem cover5RLRRRLRRL_checked : Exterior false true false (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1)⟩ : Box) := cover5RLRRRLRRL
private def cover6RRRLLLLLTree : Tree :=
  (Tree.split
    (Tree.witness (64 / 43) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 127) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-1) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (192 / 133) false))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1) true)
                      (Tree.witness (-21 / 64) true))
                    (Tree.witness (-1) true)))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (24 / 17) false)
                  (Tree.split
                    (Tree.witness (1 / 12) false)
                    (Tree.witness (192 / 137) false)))
                (Tree.witness (192 / 131) false))
              (Tree.split
                (Tree.witness (5 / 64) false)
                (Tree.split
                  (Tree.witness (-1 / 3) true)
                  (Tree.split
                    (Tree.witness (-67 / 192) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (16 / 11) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (-31 / 96) true)))))))
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 65) false)
              (Tree.witness (-1) true))
            (Tree.split
              (Tree.witness (32 / 23) false)
              (Tree.split
                (Tree.witness (-63 / 64) true)
                (Tree.split
                  (Tree.witness (64 / 47) false)
                  (Tree.witness (-1) true))))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (16 / 11) false)
              (Tree.witness (-1) true))
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 12) false)
                (Tree.witness (96 / 67) false))
              (Tree.witness (5 / 96) false)))
          (Tree.witness (-191 / 192) true)))
      (Tree.split
        (Tree.witness (192 / 143) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 43) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 137) false)
                  (Tree.witness (-192 / 191) true))
                (Tree.witness (192 / 137) false)))
            (Tree.split
              (Tree.witness (192 / 133) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (96 / 71) false)
                      (Tree.witness (-71 / 192) true))
                    (Tree.witness (48 / 35) false))
                  (Tree.split
                    (Tree.witness (19 / 192) false)
                    (Tree.witness (96 / 71) false)))
                (Tree.witness (48 / 35) false))))
          (Tree.witness (48 / 35) false)))))

private theorem cover6RRRLLLLL : Exterior false false true (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false false true (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 cover6RRRLLLLLTree (by decide +kernel)

private def cover6RRRLLLLRLLLLLTree : Tree :=
  (Tree.split
    (Tree.witness (64 / 19) true)
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 131) false)
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 43) false)
            (Tree.split
              (Tree.witness (64 / 43) false)
              (Tree.split
                (Tree.witness (11 / 192) false)
                (Tree.witness (16 / 11) false))))
          (Tree.witness (24 / 7) true)))
      (Tree.witness (64 / 43) false)))

private theorem cover6RRRLLLLRLLLLL : Exterior false false true (⟨(0), (1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false false true (⟨(0), (1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 3 cover6RRRLLLLRLLLLLTree (by decide +kernel)

private def cover6RRRLLLLRLLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (64 / 19) true)
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 131) false)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-51 / 64) true)
              (Tree.witness (96 / 67) false))))
        (Tree.witness (32 / 9) true)))
    (Tree.witness (64 / 43) false))

private theorem cover6RRRLLLLRLLLLRL : Exterior false false true (⟨(0), (1 / 4), (0), (1 / 4), (3 / 4), (1), (-1), (-3 / 4), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false false true (⟨(0), (1 / 4), (0), (1 / 4), (3 / 4), (1), (-1), (-3 / 4), (-1), (-1 / 2)⟩ : Box) 4 cover6RRRLLLLRLLLLRLTree (by decide +kernel)

private def cover6RRRLLLLRLLLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (64 / 19) true)
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 67) false)
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 45) false)
                (Tree.split
                  (Tree.witness (64 / 45) false)
                  (Tree.split
                    (Tree.witness (1 / 24) false)
                    (Tree.witness (24 / 17) false))))
              (Tree.witness (96 / 29) true)))
          (Tree.witness (192 / 133) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 45) false)
            (Tree.split
              (Tree.split
                (Tree.witness (24 / 17) false)
                (Tree.witness (-19 / 24) true))
              (Tree.witness (-157 / 192) true)))
          (Tree.witness (192 / 133) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 139) false)
                (Tree.split
                  (Tree.witness (48 / 35) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (64 / 47) false)
                      (Tree.witness (-13 / 16) true))
                    (Tree.witness (192 / 139) false))))
              (Tree.witness (16 / 5) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-157 / 192) true)
                    (Tree.witness (24 / 17) false))
                  (Tree.split
                    (Tree.witness (-79 / 96) true)
                    (Tree.split
                      (Tree.witness (32 / 23) false)
                      (Tree.witness (1 / 24) false))))
                (Tree.split
                  (Tree.witness (-77 / 96) true)
                  (Tree.split
                    (Tree.witness (-27 / 32) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-23 / 64) true)
                          (Tree.witness (-79 / 96) true))
                        (Tree.witness (-161 / 192) true))
                      (Tree.witness (-161 / 192) true)))))
              (Tree.witness (-161 / 192) true)))
          (Tree.split
            (Tree.witness (64 / 45) false)
            (Tree.split
              (Tree.split
                (Tree.witness (24 / 17) false)
                (Tree.split
                  (Tree.witness (24 / 17) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (32 / 23) false)
                      (Tree.split
                        (Tree.witness (-37 / 96) true)
                        (Tree.witness (-5 / 6) true)))
                    (Tree.witness (-25 / 64) true))))
              (Tree.witness (192 / 61) true))))))
    (Tree.witness (64 / 19) true))

private theorem cover6RRRLLLLRLLLLRRLL : Exterior false false true (⟨(0), (1 / 8), (0), (1 / 4), (3 / 4), (1), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) :=
  check_sound false false true (⟨(0), (1 / 8), (0), (1 / 4), (3 / 4), (1), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) 1 cover6RRRLLLLRLLLLRRLLTree (by decide +kernel)

private def cover6RRRLLLLRLLLLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (24 / 17) false)
            (Tree.witness (-79 / 96) true))
          (Tree.witness (16 / 11) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 24) false)
              (Tree.witness (-55 / 64) true))
            (Tree.witness (-41 / 48) true))
          (Tree.split
            (Tree.witness (24 / 17) false)
            (Tree.split
              (Tree.witness (1 / 32) false)
              (Tree.witness (-157 / 192) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-157 / 192) true)
          (Tree.split
            (Tree.witness (32 / 23) false)
            (Tree.split
              (Tree.split
                (Tree.witness (24 / 17) false)
                (Tree.witness (-13 / 16) true))
              (Tree.witness (-161 / 192) true))))
        (Tree.split
          (Tree.witness (-161 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 137) false)
                  (Tree.split
                    (Tree.witness (7 / 192) false)
                    (Tree.witness (192 / 137) false)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-79 / 96) true)
                    (Tree.witness (192 / 137) false))
                  (Tree.split
                    (Tree.witness (-5 / 6) true)
                    (Tree.split
                      (Tree.witness (192 / 139) false)
                      (Tree.witness (7 / 192) false)))))
              (Tree.split
                (Tree.witness (192 / 137) false)
                (Tree.witness (-161 / 192) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (7 / 192) false)
                (Tree.witness (-5 / 6) true))
              (Tree.witness (-83 / 96) true))))))
    (Tree.split
      (Tree.split
        (Tree.witness (32 / 9) true)
        (Tree.split
          (Tree.witness (-57 / 64) true)
          (Tree.witness (96 / 29) true)))
      (Tree.witness (-161 / 192) true)))

private theorem cover6RRRLLLLRLLLLRRLR : Exterior false false true (⟨(1 / 8), (1 / 4), (0), (1 / 4), (3 / 4), (1), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) :=
  check_sound false false true (⟨(1 / 8), (1 / 4), (0), (1 / 4), (3 / 4), (1), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) 1 cover6RRRLLLLRLLLLRRLRTree (by decide +kernel)


private theorem cover6RRRLLLLRLLLLRRL : Exterior false false true (⟨(0), (1 / 4), (0), (1 / 4), (3 / 4), (1), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (0), (1 / 4), (3 / 4), (1), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) 0 = (⟨(0), (1 / 8), (0), (1 / 4), (3 / 4), (1), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (0), (1 / 4), (3 / 4), (1), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) 0 = (⟨(1 / 8), (1 / 4), (0), (1 / 4), (3 / 4), (1), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1 / 4), (0), (1 / 4), (3 / 4), (1), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) 0 (hl.symm ▸ cover6RRRLLLLRLLLLRRLL) (hr.symm ▸ cover6RRRLLLLRLLLLRRLR)

private def cover6RRRLLLLRLLLLRRRTree : Tree :=
  (Tree.split
    (Tree.witness (96 / 67) false)
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 133) false)
        (Tree.split
          (Tree.witness (192 / 133) false)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 137) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (24 / 17) false)
                  (Tree.split
                    (Tree.witness (24 / 17) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-25 / 64) true)
                        (Tree.witness (1 / 64) false))
                      (Tree.witness (-27 / 64) true))))
                (Tree.witness (192 / 137) false)))
            (Tree.witness (-13 / 32) true))))
      (Tree.witness (16 / 5) true)))

private theorem cover6RRRLLLLRLLLLRRR : Exterior false false true (⟨(0), (1 / 4), (0), (1 / 4), (3 / 4), (1), (-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2)⟩ : Box) :=
  check_sound false false true (⟨(0), (1 / 4), (0), (1 / 4), (3 / 4), (1), (-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2)⟩ : Box) 0 cover6RRRLLLLRLLLLRRRTree (by decide +kernel)


private theorem cover6RRRLLLLRLLLLRR : Exterior false false true (⟨(0), (1 / 4), (0), (1 / 4), (3 / 4), (1), (-3 / 4), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (0), (1 / 4), (3 / 4), (1), (-3 / 4), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 4 = (⟨(0), (1 / 4), (0), (1 / 4), (3 / 4), (1), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (0), (1 / 4), (3 / 4), (1), (-3 / 4), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 4 = (⟨(0), (1 / 4), (0), (1 / 4), (3 / 4), (1), (-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1 / 4), (0), (1 / 4), (3 / 4), (1), (-3 / 4), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 4 (hl.symm ▸ cover6RRRLLLLRLLLLRRL) (hr.symm ▸ cover6RRRLLLLRLLLLRRR)


private theorem cover6RRRLLLLRLLLLR : Exterior false false true (⟨(0), (1 / 4), (0), (1 / 4), (3 / 4), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (0), (1 / 4), (3 / 4), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 3 = (⟨(0), (1 / 4), (0), (1 / 4), (3 / 4), (1), (-1), (-3 / 4), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (0), (1 / 4), (3 / 4), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 3 = (⟨(0), (1 / 4), (0), (1 / 4), (3 / 4), (1), (-3 / 4), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1 / 4), (0), (1 / 4), (3 / 4), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 3 (hl.symm ▸ cover6RRRLLLLRLLLLRL) (hr.symm ▸ cover6RRRLLLLRLLLLRR)


private theorem cover6RRRLLLLRLLLL : Exterior false false true (⟨(0), (1 / 4), (0), (1 / 4), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (0), (1 / 4), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 2 = (⟨(0), (1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (0), (1 / 4), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 2 = (⟨(0), (1 / 4), (0), (1 / 4), (3 / 4), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1 / 4), (0), (1 / 4), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 2 (hl.symm ▸ cover6RRRLLLLRLLLLL) (hr.symm ▸ cover6RRRLLLLRLLLLR)

private def cover6RRRLLLLRLLLRTree : Tree :=
  (Tree.witness (24 / 7) true)

private theorem cover6RRRLLLLRLLLR : Exterior false false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 2 cover6RRRLLLLRLLLRTree (by decide +kernel)


private theorem cover6RRRLLLLRLLL : Exterior false false true (⟨(0), (1 / 4), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(0), (1 / 4), (0), (1 / 4), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(0), (1 / 4), (1 / 4), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1 / 4), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 1 (hl.symm ▸ cover6RRRLLLLRLLLL) (hr.symm ▸ cover6RRRLLLLRLLLR)

private def cover6RRRLLLLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (32 / 21) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 131) false)
                (Tree.split
                  (Tree.witness (16 / 11) false)
                  (Tree.witness (5 / 192) false)))
              (Tree.witness (-167 / 192) true))
            (Tree.split
              (Tree.witness (1 / 48) false)
              (Tree.witness (-179 / 192) true)))
          (Tree.witness (192 / 131) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (3 / 2) false)
                  (Tree.split
                    (Tree.witness (-5 / 6) true)
                    (Tree.witness (3 / 2) false)))
                (Tree.witness (-151 / 192) true))
              (Tree.witness (-79 / 96) true))
            (Tree.witness (-19 / 24) true))
          (Tree.witness (16 / 11) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-55 / 64) true)
                    (Tree.witness (24 / 17) false))
                  (Tree.witness (1 / 64) false))
                (Tree.witness (-5 / 6) true))
              (Tree.witness (-85 / 96) true))
            (Tree.witness (-83 / 96) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (24 / 17) false)
                (Tree.split
                  (Tree.witness (32 / 23) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (48 / 35) false)
                          (Tree.split
                            (Tree.split
                              (Tree.witness (-161 / 192) true)
                              (Tree.witness (64 / 45) false))
                            (Tree.witness (1 / 64) false)))
                        (Tree.witness (192 / 139) false))
                      (Tree.witness (1 / 96) false))
                    (Tree.witness (192 / 137) false))))
              (Tree.witness (32 / 23) false))
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 23) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-77 / 96) true)
                    (Tree.witness (16 / 11) false))
                  (Tree.split
                    (Tree.witness (-27 / 32) true)
                    (Tree.witness (32 / 23) false))))
              (Tree.witness (48 / 35) false))))))
    (Tree.split
      (Tree.witness (32 / 23) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-169 / 192) true)
          (Tree.witness (192 / 59) true))
        (Tree.split
          (Tree.witness (-15 / 16) true)
          (Tree.witness (192 / 139) false)))))

private theorem cover6RRRLLLLRLLR : Exterior false false true (⟨(1 / 4), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false false true (⟨(1 / 4), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 1 cover6RRRLLLLRLLRTree (by decide +kernel)


private theorem cover6RRRLLLLRLL : Exterior false false true (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(0), (1 / 4), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 0 (hl.symm ▸ cover6RRRLLLLRLLL) (hr.symm ▸ cover6RRRLLLLRLLR)

private def cover6RRRLLLLRLRTree : Tree :=
  (Tree.witness (24 / 17) false)

private theorem cover6RRRLLLLRLR : Exterior false false true (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound false false true (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 0 cover6RRRLLLLRLRTree (by decide +kernel)


private theorem cover6RRRLLLLRL : Exterior false false true (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover6RRRLLLLRLL) (hr.symm ▸ cover6RRRLLLLRLR)

private def cover6RRRLLLLRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (16 / 11) false)
              (Tree.witness (-65 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (24 / 17) false)
                  (Tree.witness (1 / 24) false))
                (Tree.witness (96 / 67) false))
              (Tree.witness (-65 / 192) true)))
          (Tree.split
            (Tree.witness (32 / 23) false)
            (Tree.split
              (Tree.witness (24 / 7) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 47) false)
                  (Tree.witness (-29 / 32) true))
                (Tree.witness (192 / 139) false)))))
        (Tree.split
          (Tree.witness (3 / 64) false)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 133) false)
              (Tree.witness (-11 / 12) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-11 / 12) true)
                (Tree.witness (64 / 45) false))
              (Tree.witness (-175 / 192) true)))))
      (Tree.split
        (Tree.witness (32 / 23) false)
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 137) false)
            (Tree.split
              (Tree.witness (64 / 45) false)
              (Tree.witness (-23 / 64) true)))
          (Tree.witness (192 / 139) false))))
    (Tree.split
      (Tree.witness (1 / 24) false)
      (Tree.split
        (Tree.witness (-23 / 64) true)
        (Tree.witness (11 / 192) false))))

private theorem cover6RRRLLLLRRLLLL : Exterior false false true (⟨(0), (1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false false true (⟨(0), (1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 3 cover6RRRLLLLRRLLLLTree (by decide +kernel)

private def cover6RRRLLLLRRLLLRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-11 / 32) true)
            (Tree.witness (64 / 47) false))
          (Tree.witness (3 / 64) false))
        (Tree.witness (192 / 145) false))
      (Tree.split
        (Tree.witness (1 / 32) false)
        (Tree.witness (-23 / 64) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-65 / 192) true)
                    (Tree.witness (1 / 24) false))
                  (Tree.witness (-23 / 64) true))
                (Tree.witness (-17 / 48) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-23 / 64) true)
                      (Tree.split
                        (Tree.witness (64 / 47) false)
                        (Tree.witness (-79 / 96) true)))
                    (Tree.witness (3 / 64) false))
                  (Tree.split
                    (Tree.witness (-17 / 48) true)
                    (Tree.split
                      (Tree.witness (-3 / 8) true)
                      (Tree.witness (192 / 143) false))))
                (Tree.witness (-11 / 32) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 139) false)
                (Tree.split
                  (Tree.witness (3 / 64) false)
                  (Tree.witness (64 / 47) false)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-27 / 32) true)
                  (Tree.witness (48 / 35) false))
                (Tree.split
                  (Tree.witness (-163 / 192) true)
                  (Tree.split
                    (Tree.witness (96 / 71) false)
                    (Tree.witness (-27 / 32) true))))))
          (Tree.split
            (Tree.witness (1 / 24) false)
            (Tree.witness (-55 / 64) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-73 / 192) true)
            (Tree.witness (48 / 35) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-35 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-71 / 192) true)
                    (Tree.witness (7 / 192) false))
                  (Tree.witness (-19 / 48) true))
                (Tree.witness (-71 / 192) true)))
            (Tree.split
              (Tree.witness (192 / 143) false)
              (Tree.split
                (Tree.witness (64 / 47) false)
                (Tree.split
                  (Tree.witness (1 / 24) false)
                  (Tree.witness (96 / 71) false)))))))
      (Tree.split
        (Tree.witness (7 / 192) false)
        (Tree.split
          (Tree.witness (-23 / 64) true)
          (Tree.witness (5 / 192) false)))))

private theorem cover6RRRLLLLRRLLLRLLLL : Exterior false false true (⟨(0), (1 / 8), (0), (1 / 8), (3 / 4), (1), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) :=
  check_sound false false true (⟨(0), (1 / 8), (0), (1 / 8), (3 / 4), (1), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) 2 cover6RRRLLLLRRLLLRLLLLTree (by decide +kernel)

private def cover6RRRLLLLRRLLLRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192 / 143) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (1 / 24) false)
            (Tree.witness (-43 / 48) true))
          (Tree.witness (-29 / 32) true))
        (Tree.witness (64 / 49) false)))
    (Tree.split
      (Tree.split
        (Tree.witness (-27 / 32) true)
        (Tree.witness (192 / 143) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (5 / 96) false)
              (Tree.split
                (Tree.witness (-169 / 192) true)
                (Tree.witness (5 / 192) false)))
            (Tree.witness (-175 / 192) true))
          (Tree.witness (-11 / 12) true))
        (Tree.split
          (Tree.witness (192 / 149) false)
          (Tree.split
            (Tree.split
              (Tree.witness (7 / 192) false)
              (Tree.split
                (Tree.witness (-7 / 8) true)
                (Tree.witness (1 / 64) false)))
            (Tree.witness (-11 / 12) true))))))

private theorem cover6RRRLLLLRRLLLRLLLR : Exterior false false true (⟨(0), (1 / 8), (1 / 8), (1 / 4), (3 / 4), (1), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) :=
  check_sound false false true (⟨(0), (1 / 8), (1 / 8), (1 / 4), (3 / 4), (1), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) 2 cover6RRRLLLLRRLLLRLLLRTree (by decide +kernel)


private theorem cover6RRRLLLLRRLLLRLLL : Exterior false false true (⟨(0), (1 / 8), (0), (1 / 4), (3 / 4), (1), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 8), (0), (1 / 4), (3 / 4), (1), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) 1 = (⟨(0), (1 / 8), (0), (1 / 8), (3 / 4), (1), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 8), (0), (1 / 4), (3 / 4), (1), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) 1 = (⟨(0), (1 / 8), (1 / 8), (1 / 4), (3 / 4), (1), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1 / 8), (0), (1 / 4), (3 / 4), (1), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) 1 (hl.symm ▸ cover6RRRLLLLRRLLLRLLLL) (hr.symm ▸ cover6RRRLLLLRRLLLRLLLR)

private def cover6RRRLLLLRRLLLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (7 / 192) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-55 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 32) false)
              (Tree.split
                (Tree.witness (3 / 64) false)
                (Tree.witness (-55 / 64) true)))
            (Tree.witness (1 / 96) false)))
        (Tree.witness (1 / 192) false)))
    (Tree.witness (-7 / 8) true))

private theorem cover6RRRLLLLRRLLLRLLR : Exterior false false true (⟨(1 / 8), (1 / 4), (0), (1 / 4), (3 / 4), (1), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) :=
  check_sound false false true (⟨(1 / 8), (1 / 4), (0), (1 / 4), (3 / 4), (1), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) 1 cover6RRRLLLLRRLLLRLLRTree (by decide +kernel)


private theorem cover6RRRLLLLRRLLLRLL : Exterior false false true (⟨(0), (1 / 4), (0), (1 / 4), (3 / 4), (1), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (0), (1 / 4), (3 / 4), (1), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) 0 = (⟨(0), (1 / 8), (0), (1 / 4), (3 / 4), (1), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (0), (1 / 4), (3 / 4), (1), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) 0 = (⟨(1 / 8), (1 / 4), (0), (1 / 4), (3 / 4), (1), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1 / 4), (0), (1 / 4), (3 / 4), (1), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) 0 (hl.symm ▸ cover6RRRLLLLRRLLLRLLL) (hr.symm ▸ cover6RRRLLLLRRLLLRLLR)

private def cover6RRRLLLLRRLLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-73 / 192) true)
        (Tree.split
          (Tree.witness (96 / 71) false)
          (Tree.witness (-25 / 64) true)))
      (Tree.witness (192 / 145) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 139) false)
              (Tree.split
                (Tree.witness (-73 / 192) true)
                (Tree.witness (32 / 23) false)))
            (Tree.witness (-19 / 48) true))
          (Tree.split
            (Tree.witness (1 / 48) false)
            (Tree.witness (-77 / 192) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 32) true)
                (Tree.witness (96 / 71) false))
              (Tree.split
                (Tree.witness (5 / 192) false)
                (Tree.split
                  (Tree.witness (192 / 143) false)
                  (Tree.split
                    (Tree.witness (64 / 47) false)
                    (Tree.witness (1 / 64) false)))))
            (Tree.witness (-77 / 192) true))
          (Tree.split
            (Tree.witness (1 / 48) false)
            (Tree.witness (-13 / 32) true))))
      (Tree.split
        (Tree.witness (48 / 37) false)
        (Tree.split
          (Tree.witness (192 / 143) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 73) false)
                  (Tree.split
                    (Tree.witness (4 / 3) false)
                    (Tree.witness (1 / 96) false)))
                (Tree.witness (-29 / 32) true))
              (Tree.witness (-175 / 192) true))
            (Tree.witness (4 / 3) false))))))

private theorem cover6RRRLLLLRRLLLRLR : Exterior false false true (⟨(0), (1 / 4), (0), (1 / 4), (3 / 4), (1), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) :=
  check_sound false false true (⟨(0), (1 / 4), (0), (1 / 4), (3 / 4), (1), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) 0 cover6RRRLLLLRRLLLRLRTree (by decide +kernel)


private theorem cover6RRRLLLLRRLLLRL : Exterior false false true (⟨(0), (1 / 4), (0), (1 / 4), (3 / 4), (1), (-1 / 2), (-1 / 4), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (0), (1 / 4), (3 / 4), (1), (-1 / 2), (-1 / 4), (-1), (-1 / 2)⟩ : Box) 4 = (⟨(0), (1 / 4), (0), (1 / 4), (3 / 4), (1), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (0), (1 / 4), (3 / 4), (1), (-1 / 2), (-1 / 4), (-1), (-1 / 2)⟩ : Box) 4 = (⟨(0), (1 / 4), (0), (1 / 4), (3 / 4), (1), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1 / 4), (0), (1 / 4), (3 / 4), (1), (-1 / 2), (-1 / 4), (-1), (-1 / 2)⟩ : Box) 4 (hl.symm ▸ cover6RRRLLLLRRLLLRLL) (hr.symm ▸ cover6RRRLLLLRRLLLRLR)

private def cover6RRRLLLLRRLLLRRTree : Tree :=
  (Tree.split
    (Tree.witness (1 / 32) false)
    (Tree.split
      (Tree.split
        (Tree.witness (-77 / 192) true)
        (Tree.split
          (Tree.witness (-23 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-23 / 64) true)
                (Tree.witness (1 / 32) false))
              (Tree.witness (-37 / 96) true))
            (Tree.witness (-37 / 96) true))))
      (Tree.split
        (Tree.witness (-37 / 96) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 192) false)
              (Tree.witness (24 / 19) false))
            (Tree.witness (-71 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 192) false)
              (Tree.split
                (Tree.witness (-35 / 96) true)
                (Tree.witness (0) false)))
            (Tree.witness (-35 / 96) true))))))

private theorem cover6RRRLLLLRRLLLRR : Exterior false false true (⟨(0), (1 / 4), (0), (1 / 4), (3 / 4), (1), (-1 / 4), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false false true (⟨(0), (1 / 4), (0), (1 / 4), (3 / 4), (1), (-1 / 4), (0), (-1), (-1 / 2)⟩ : Box) 4 cover6RRRLLLLRRLLLRRTree (by decide +kernel)


private theorem cover6RRRLLLLRRLLLR : Exterior false false true (⟨(0), (1 / 4), (0), (1 / 4), (3 / 4), (1), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (0), (1 / 4), (3 / 4), (1), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 3 = (⟨(0), (1 / 4), (0), (1 / 4), (3 / 4), (1), (-1 / 2), (-1 / 4), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (0), (1 / 4), (3 / 4), (1), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 3 = (⟨(0), (1 / 4), (0), (1 / 4), (3 / 4), (1), (-1 / 4), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1 / 4), (0), (1 / 4), (3 / 4), (1), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 3 (hl.symm ▸ cover6RRRLLLLRRLLLRL) (hr.symm ▸ cover6RRRLLLLRRLLLRR)


private theorem cover6RRRLLLLRRLLL : Exterior false false true (⟨(0), (1 / 4), (0), (1 / 4), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (0), (1 / 4), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 2 = (⟨(0), (1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (0), (1 / 4), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 2 = (⟨(0), (1 / 4), (0), (1 / 4), (3 / 4), (1), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1 / 4), (0), (1 / 4), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 2 (hl.symm ▸ cover6RRRLLLLRRLLLL) (hr.symm ▸ cover6RRRLLLLRRLLLR)

private def cover6RRRLLLLRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (24 / 7) true)
          (Tree.witness (-91 / 96) true))
        (Tree.witness (16 / 5) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 149) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-23 / 24) true)
                  (Tree.witness (96 / 73) false))
                (Tree.witness (-31 / 96) true)))
            (Tree.witness (-191 / 192) true))
          (Tree.witness (-1) true))
        (Tree.split
          (Tree.witness (24 / 19) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 35) false)
                (Tree.witness (-1) true))
              (Tree.split
                (Tree.witness (64 / 49) false)
                (Tree.witness (1 / 64) false)))
            (Tree.witness (-1) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 59) true)
              (Tree.witness (-167 / 192) true))
            (Tree.witness (-89 / 96) true))
          (Tree.witness (-91 / 96) true))
        (Tree.witness (192 / 149) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-61 / 64) true)
                  (Tree.split
                    (Tree.witness (48 / 37) false)
                    (Tree.witness (-187 / 192) true)))
                (Tree.witness (1 / 64) false))
              (Tree.split
                (Tree.witness (-89 / 96) true)
                (Tree.witness (1 / 64) false)))
            (Tree.witness (-63 / 64) true))
          (Tree.witness (-1) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 145) false)
                (Tree.witness (-67 / 192) true))
              (Tree.split
                (Tree.witness (192 / 151) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-67 / 192) true)
                    (Tree.witness (1 / 192) false))
                  (Tree.witness (-71 / 192) true))))
            (Tree.witness (192 / 163) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-63 / 64) true)
                  (Tree.witness (192 / 145) false))
                (Tree.witness (1 / 96) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-63 / 64) true)
                  (Tree.witness (192 / 151) false))
                (Tree.witness (1 / 192) false)))
            (Tree.witness (-1) true))))))

private theorem cover6RRRLLLLRRLLR : Exterior false false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 2 cover6RRRLLLLRRLLRTree (by decide +kernel)


private theorem cover6RRRLLLLRRLL : Exterior false false true (⟨(0), (1 / 4), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(0), (1 / 4), (0), (1 / 4), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(0), (1 / 4), (1 / 4), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1 / 4), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 1 (hl.symm ▸ cover6RRRLLLLRRLLL) (hr.symm ▸ cover6RRRLLLLRRLLR)

private def cover6RRRLLLLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (1 / 32) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 131) false)
                  (Tree.witness (5 / 192) false))
                (Tree.split
                  (Tree.witness (32 / 23) false)
                  (Tree.witness (1 / 96) false)))
              (Tree.witness (4 / 3) false))
            (Tree.split
              (Tree.witness (5 / 192) false)
              (Tree.split
                (Tree.witness (24 / 17) false)
                (Tree.split
                  (Tree.witness (96 / 67) false)
                  (Tree.witness (-47 / 48) true))))))
        (Tree.witness (1 / 96) false))
      (Tree.split
        (Tree.split
          (Tree.witness (1 / 64) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (1 / 96) false)
                    (Tree.witness (192 / 139) false))
                  (Tree.witness (1 / 192) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (1 / 192) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-5 / 12) true)
                        (Tree.witness (48 / 35) false))
                      (Tree.witness (1 / 96) false)))
                  (Tree.witness (0) false)))
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 139) false)
                  (Tree.split
                    (Tree.witness (-61 / 64) true)
                    (Tree.witness (96 / 71) false)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-59 / 64) true)
                    (Tree.witness (192 / 139) false))
                  (Tree.split
                    (Tree.witness (-61 / 64) true)
                    (Tree.split
                      (Tree.witness (192 / 149) false)
                      (Tree.witness (-89 / 96) true))))))
            (Tree.split
              (Tree.witness (-1 / 192) false)
              (Tree.witness (-173 / 192) true))))
        (Tree.witness (-1 / 96) false)))
    (Tree.split
      (Tree.witness (-179 / 192) true)
      (Tree.witness (-179 / 192) true)))

private theorem cover6RRRLLLLRRLR : Exterior false false true (⟨(1 / 4), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false false true (⟨(1 / 4), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 1 cover6RRRLLLLRRLRTree (by decide +kernel)


private theorem cover6RRRLLLLRRL : Exterior false false true (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(0), (1 / 4), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 (hl.symm ▸ cover6RRRLLLLRRLL) (hr.symm ▸ cover6RRRLLLLRRLR)

private def cover6RRRLLLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (24 / 17) false)
        (Tree.witness (-3 / 8) true))
      (Tree.split
        (Tree.witness (4 / 3) false)
        (Tree.witness (-19 / 48) true)))
    (Tree.witness (96 / 77) false))

private theorem cover6RRRLLLLRRRL : Exterior false false true (⟨(0), (1 / 4), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound false false true (⟨(0), (1 / 4), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 cover6RRRLLLLRRRLTree (by decide +kernel)

private def cover6RRRLLLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 137) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-25 / 64) true)
              (Tree.split
                (Tree.witness (96 / 73) false)
                (Tree.split
                  (Tree.witness (64 / 47) false)
                  (Tree.witness (-37 / 96) true))))
            (Tree.split
              (Tree.witness (5 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 137) false)
                  (Tree.witness (0) false))
                (Tree.split
                  (Tree.witness (96 / 71) false)
                  (Tree.witness (-1 / 64) false)))))
          (Tree.witness (48 / 37) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-19 / 48) true)
              (Tree.witness (96 / 71) false))
            (Tree.split
              (Tree.split
                (Tree.witness (4 / 3) false)
                (Tree.split
                  (Tree.witness (48 / 35) false)
                  (Tree.split
                    (Tree.witness (-1 / 64) false)
                    (Tree.witness (-41 / 96) true))))
              (Tree.witness (192 / 143) false)))
          (Tree.witness (64 / 47) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-5 / 12) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 73) false)
                  (Tree.witness (-19 / 48) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (1 / 96) false)
                    (Tree.witness (-13 / 32) true))
                  (Tree.witness (-19 / 48) true))))
            (Tree.split
              (Tree.witness (-1 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 25) false)
                  (Tree.witness (-5 / 192) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-5 / 192) false)
                    (Tree.witness (64 / 49) false))
                  (Tree.witness (-7 / 192) false)))))
          (Tree.split
            (Tree.witness (-43 / 96) true)
            (Tree.split
              (Tree.witness (-11 / 24) true)
              (Tree.witness (192 / 151) false))))))
    (Tree.split
      (Tree.witness (192 / 151) false)
      (Tree.split
        (Tree.witness (64 / 47) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 155) false)
                (Tree.split
                  (Tree.witness (64 / 49) false)
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (32 / 25) false))))
              (Tree.witness (192 / 157) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (4 / 3) false)
                  (Tree.witness (-1) true))
                (Tree.split
                  (Tree.witness (32 / 25) false)
                  (Tree.witness (-1) true)))
              (Tree.witness (-1) true)))
          (Tree.witness (64 / 49) false)))))

private theorem cover6RRRLLLLRRRR : Exterior false false true (⟨(1 / 4), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound false false true (⟨(1 / 4), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 cover6RRRLLLLRRRRTree (by decide +kernel)


private theorem cover6RRRLLLLRRR : Exterior false false true (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 = (⟨(0), (1 / 4), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 (hl.symm ▸ cover6RRRLLLLRRRL) (hr.symm ▸ cover6RRRLLLLRRRR)


private theorem cover6RRRLLLLRR : Exterior false false true (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover6RRRLLLLRRL) (hr.symm ▸ cover6RRRLLLLRRR)


private theorem cover6RRRLLLLR : Exterior false false true (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover6RRRLLLLRL) (hr.symm ▸ cover6RRRLLLLRR)


private theorem cover6RRRLLLL : Exterior false false true (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover6RRRLLLLL) (hr.symm ▸ cover6RRRLLLLR)

private def cover6RRRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 53) true)
        (Tree.witness (192 / 133) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.split
                (Tree.witness (48 / 13) true)
                (Tree.witness (-1) true)))
            (Tree.witness (-1) true))
          (Tree.witness (-1) true))
        (Tree.split
          (Tree.witness (48 / 37) false)
          (Tree.split
            (Tree.witness (192 / 145) false)
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.witness (24 / 19) false))))))
    (Tree.split
      (Tree.witness (64 / 21) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 9) true)
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (96 / 31) true)))
              (Tree.split
                (Tree.witness (64 / 19) true)
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.split
                    (Tree.witness (96 / 31) true)
                    (Tree.witness (-1) true)))))
            (Tree.witness (64 / 21) true))
          (Tree.witness (-1) true))
        (Tree.split
          (Tree.witness (48 / 17) true)
          (Tree.split
            (Tree.witness (48 / 41) false)
            (Tree.witness (64 / 23) true))))))

private theorem cover6RRRLLLR : Exterior false false true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false false true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 cover6RRRLLLRTree (by decide +kernel)


private theorem cover6RRRLLL : Exterior false false true (⟨(0), (1 / 2), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1 / 2), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover6RRRLLLL) (hr.symm ▸ cover6RRRLLLR)

private def cover6RRRLLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (3 / 2) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (96 / 67) false))
              (Tree.witness (-1) true)))
          (Tree.witness (-1) true))
        (Tree.witness (-1) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 43) false)
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (192 / 137) false)))
            (Tree.split
              (Tree.witness (192 / 133) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (11 / 192) false)
                    (Tree.witness (-1) true))
                  (Tree.split
                    (Tree.witness (7 / 192) false)
                    (Tree.witness (-1) true)))
                (Tree.witness (48 / 35) false))))
          (Tree.witness (48 / 35) false))
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 45) false)
            (Tree.split
              (Tree.witness (192 / 131) false)
              (Tree.split
                (Tree.witness (-32 / 31) true)
                (Tree.witness (192 / 139) false))))
          (Tree.witness (32 / 23) false)))))

private theorem cover6RRRLLRLL : Exterior false false true (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false false true (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 cover6RRRLLRLLTree (by decide +kernel)

private def cover6RRRLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 125) false)
            (Tree.split
              (Tree.witness (-57 / 64) true)
              (Tree.witness (96 / 65) false)))
          (Tree.split
            (Tree.witness (96) false)
            (Tree.split
              (Tree.witness (-173 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1 / 96) false)
                  (Tree.witness (32) false))
                (Tree.witness (-1 / 32) false)))))
        (Tree.split
          (Tree.witness (32 / 23) false)
          (Tree.witness (-51 / 64) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (96) false)
            (Tree.split
              (Tree.witness (-179 / 192) true)
              (Tree.witness (32 / 21) false)))
          (Tree.witness (-5 / 192) false))
        (Tree.witness (64) false)))
    (Tree.witness (64 / 45) false))

private theorem cover6RRRLLRLRL : Exterior false false true (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (0)⟩ : Box) :=
  check_sound false false true (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 cover6RRRLLRLRLTree (by decide +kernel)

private def cover6RRRLLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (1 / 48) false)
      (Tree.witness (-1) true))
    (Tree.split
      (Tree.witness (-1 / 64) false)
      (Tree.witness (-1) true)))

private theorem cover6RRRLLRLRRL : Exterior false false true (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false false true (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 cover6RRRLLRLRRLTree (by decide +kernel)

private def cover6RRRLLRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 137) false)
          (Tree.split
            (Tree.witness (1 / 48) false)
            (Tree.witness (192 / 149) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 145) false)
                  (Tree.split
                    (Tree.witness (48 / 35) false)
                    (Tree.witness (-1 / 96) false)))
                (Tree.witness (192 / 143) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (4 / 3) false)
                  (Tree.witness (192 / 13) false))
                (Tree.witness (192 / 143) false)))
            (Tree.witness (64 / 47) false))
          (Tree.split
            (Tree.witness (-1 / 48) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (4 / 3) false)
                    (Tree.witness (-7 / 16) true))
                  (Tree.witness (-85 / 192) true))
                (Tree.witness (24 / 19) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 143) false)
                    (Tree.witness (-1 / 96) false))
                  (Tree.split
                    (Tree.witness (48 / 37) false)
                    (Tree.witness (-1 / 48) false)))
                (Tree.witness (192 / 151) false))))))
      (Tree.split
        (Tree.split
          (Tree.witness (24 / 17) false)
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.witness (96 / 71) false)))
        (Tree.split
          (Tree.witness (64 / 47) false)
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.witness (48 / 37) false)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (24 / 17) false)
          (Tree.split
            (Tree.witness (-1 / 64) false)
            (Tree.witness (64 / 49) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1 / 48) false)
                (Tree.witness (64 / 47) false))
              (Tree.witness (192 / 11) false))
            (Tree.witness (48 / 35) false))
          (Tree.split
            (Tree.witness (-3 / 64) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (96 / 71) false)
                    (Tree.witness (-5 / 192) false))
                  (Tree.split
                    (Tree.witness (64 / 49) false)
                    (Tree.witness (-7 / 192) false)))
                (Tree.witness (32 / 25) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (24 / 19) false)
                  (Tree.split
                    (Tree.witness (32 / 3) false)
                    (Tree.witness (-3 / 64) false)))
                (Tree.witness (48 / 37) false))))))
      (Tree.split
        (Tree.witness (32 / 25) false)
        (Tree.split
          (Tree.witness (48 / 35) false)
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.witness (96 / 73) false))))))

private theorem cover6RRRLLRLRRR : Exterior false false true (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound false false true (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 cover6RRRLLRLRRRTree (by decide +kernel)


private theorem cover6RRRLLRLRR : Exterior false false true (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover6RRRLLRLRRL) (hr.symm ▸ cover6RRRLLRLRRR)


private theorem cover6RRRLLRLR : Exterior false false true (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover6RRRLLRLRL) (hr.symm ▸ cover6RRRLLRLRR)


private theorem cover6RRRLLRL : Exterior false false true (⟨(1 / 2), (1), (0), (1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(1 / 2), (1), (0), (1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover6RRRLLRLL) (hr.symm ▸ cover6RRRLLRLR)

private def cover6RRRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-1) true)
        (Tree.witness (192 / 133) false))
      (Tree.split
        (Tree.witness (-1) true)
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 145) false)
            (Tree.witness (-1) true))
          (Tree.witness (-1) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (-179 / 192) true)
        (Tree.witness (192 / 143) false))
      (Tree.split
        (Tree.witness (-1) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 77) false)
              (Tree.split
                (Tree.witness (96 / 73) false)
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (32 / 25) false))))
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 67) true)
                (Tree.witness (-1) true))
              (Tree.split
                (Tree.witness (48 / 17) true)
                (Tree.witness (-1) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (24 / 19) false)
              (Tree.split
                (Tree.witness (4 / 3) false)
                (Tree.witness (-1) true)))
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.split
                (Tree.witness (24) false)
                (Tree.witness (-1) true))))))))

private theorem cover6RRRLLRR : Exterior false false true (⟨(1 / 2), (1), (1 / 2), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false false true (⟨(1 / 2), (1), (1 / 2), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 cover6RRRLLRRTree (by decide +kernel)


private theorem cover6RRRLLR : Exterior false false true (⟨(1 / 2), (1), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(1 / 2), (1), (0), (1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(1 / 2), (1), (1 / 2), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(1 / 2), (1), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover6RRRLLRL) (hr.symm ▸ cover6RRRLLRR)


private theorem cover6RRRLL : Exterior false false true (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(0), (1 / 2), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(1 / 2), (1), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover6RRRLLL) (hr.symm ▸ cover6RRRLLR)

public theorem cover6RRRLL_checked : Exterior false false true (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := cover6RRRLL

end CFM.Six.PhaseCover
