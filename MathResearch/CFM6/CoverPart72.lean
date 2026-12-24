module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover2RRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-157 / 192) true)
          (Tree.split
            (Tree.witness (-47 / 48) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-24 / 13) false)
                (Tree.witness (-11 / 12) true))
              (Tree.witness (-59 / 64) true))))
        (Tree.split
          (Tree.witness (-13 / 16) true)
          (Tree.witness (-31 / 32) true)))
      (Tree.witness (-169 / 192) true))
    (Tree.witness (-43 / 48) true))

private theorem cover2RRRLL : Exterior true false true (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 0 cover2RRRLLTree (by decide +kernel)

private def cover2RRRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-19 / 24) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-48 / 25) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-77 / 96) true))
                      (Tree.witness (-53 / 64) true)))
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.split
                (Tree.witness (-161 / 192) true)
                (Tree.split
                  (Tree.witness (-192 / 103) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 19) true)
                      (Tree.witness (-163 / 192) true))
                    (Tree.witness (-41 / 48) true)))))
            (Tree.split
              (Tree.split
                (Tree.witness (-41 / 48) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-96 / 47) false)
                    (Tree.witness (-57 / 64) true))
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-29 / 32) true)))
          (Tree.witness (-19 / 24) true))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.split
      (Tree.witness (-149 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-27 / 32) true)
                (Tree.witness (-64 / 31) false))
              (Tree.split
                (Tree.witness (11 / 32) false)
                (Tree.witness (-192 / 91) false)))
            (Tree.witness (-179 / 192) true))
          (Tree.witness (-15 / 16) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-37 / 48) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (1 / 4) false)
                      (Tree.witness (-64 / 29) false))
                    (Tree.witness (53 / 192) false))
                  (Tree.witness (-79 / 96) true))))
            (Tree.witness (-89 / 96) true))
          (Tree.witness (-89 / 96) true)))))

private theorem cover2RRRLRLL : Exterior true false true (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 cover2RRRLRLLTree (by decide +kernel)

private def cover2RRRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-155 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-85 / 96) true)
                (Tree.split
                  (Tree.witness (-169 / 192) true)
                  (Tree.witness (-41 / 48) true)))
              (Tree.witness (-15 / 16) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-169 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-91 / 96) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-91 / 96) true)
                          (Tree.split
                            (Tree.witness (-1) true)
                            (Tree.witness (181 / 192) false)))
                        (Tree.witness (-1) true)))
                    (Tree.witness (-1) true))
                  (Tree.split
                    (Tree.witness (95 / 96) false)
                    (Tree.witness (-91 / 96) true))))
              (Tree.witness (-61 / 64) true)))
          (Tree.witness (-15 / 16) true))
        (Tree.witness (-161 / 192) true)))
    (Tree.split
      (Tree.witness (-151 / 192) true)
      (Tree.witness (-11 / 12) true)))

private theorem cover2RRRLRLR : Exterior true false true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 cover2RRRLRLRTree (by decide +kernel)


private theorem cover2RRRLRL : Exterior true false true (⟨(0), (1 / 2), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover2RRRLRLL) (hr.symm ▸ cover2RRRLRLR)

private def cover2RRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-151 / 192) true)
      (Tree.split
        (Tree.witness (-27 / 32) true)
        (Tree.witness (-89 / 96) true)))
    (Tree.witness (-7 / 8) true))

private theorem cover2RRRLRR : Exterior true false true (⟨(1 / 2), (1), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (1), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 cover2RRRLRRTree (by decide +kernel)


private theorem cover2RRRLR : Exterior true false true (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(0), (1 / 2), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(1 / 2), (1), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover2RRRLRL) (hr.symm ▸ cover2RRRLRR)


private theorem cover2RRRL : Exterior true false true (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover2RRRLL) (hr.symm ▸ cover2RRRLR)

public theorem cover2RRRL_checked : Exterior true false true (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (-1), (1)⟩ : Box) := cover2RRRL
private def cover5LLRRRRLLLLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-15 / 64) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-11 / 48) true)
            (Tree.split
              (Tree.witness (-49 / 192) true)
              (Tree.witness (-64 / 29) true)))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-192 / 83) true))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.witness (-96 / 41) true)
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRLLLLLL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 cover5LLRRRRLLLLLLTree (by decide +kernel)

private def cover5LLRRRRLLLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 29) true)
        (Tree.split
          (Tree.witness (-23 / 96) true)
          (Tree.witness (48 / 7) true)))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-11 / 48) true)
          (Tree.split
            (Tree.witness (-5 / 24) true)
            (Tree.split
              (Tree.witness (192 / 29) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-7 / 32) true)
                    (Tree.witness (192 / 31) true))
                  (Tree.split
                    (Tree.witness (-43 / 192) true)
                    (Tree.witness (64 / 11) true)))
                (Tree.witness (-1 / 4) true)))))
        (Tree.split
          (Tree.witness (-11 / 48) true)
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 7) true)
              (Tree.witness (-5 / 24) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 5) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-11 / 48) true)
                      (Tree.split
                        (Tree.witness (192 / 29) true)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-7 / 32) true)
                            (Tree.witness (3 / 16) false))
                          (Tree.witness (-25 / 96) true))))
                    (Tree.witness (192 / 29) true)))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-43 / 192) true)
                    (Tree.split
                      (Tree.witness (-5 / 24) true)
                      (Tree.split
                        (Tree.witness (32 / 5) true)
                        (Tree.witness (-13 / 64) true))))
                  (Tree.split
                    (Tree.witness (-7 / 32) true)
                    (Tree.split
                      (Tree.witness (6) true)
                      (Tree.split
                        (Tree.witness (6) true)
                        (Tree.witness (17 / 96) false)))))
                (Tree.witness (-25 / 96) true))))))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRLLLLLRL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 cover5LLRRRRLLLLLRLTree (by decide +kernel)

private def cover5LLRRRRLLLLLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-192 / 85) true)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.witness (-5 / 16) true)
        (Tree.witness (-192 / 85) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (48 / 7) true)
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 5) true)
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 9) true)
                (Tree.witness (-192 / 85) true))
              (Tree.witness (64 / 9) true)))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 29) true)
              (Tree.split
                (Tree.witness (96 / 13) true)
                (Tree.witness (-192 / 85) true)))
            (Tree.split
              (Tree.witness (-23 / 64) true)
              (Tree.split
                (Tree.witness (-59 / 192) true)
                (Tree.witness (-43 / 96) true))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (-16 / 7) true)
          (Tree.split
            (Tree.witness (-64 / 27) true)
            (Tree.witness (-1638027 / 6250000) true))))))

private theorem cover5LLRRRRLLLLLRRLLL : Exterior false true false (⟨(-1 / 2), (-3 / 8), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (0), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-3 / 8), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (0), (1 / 4)⟩ : Box) 1 cover5LLRRRRLLLLLRRLLLTree (by decide +kernel)

private def cover5LLRRRRLLLLLRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-49 / 192) true)
                (Tree.witness (-96 / 43) true)))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-192 / 83) true))))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.witness (-192 / 79) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 7) true)
                (Tree.split
                  (Tree.witness (32 / 5) true)
                  (Tree.witness (-192 / 83) true)))
              (Tree.witness (48 / 7) true))
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 5) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-192 / 83) true)
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.witness (192 / 31) true)))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.witness (-27 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 85) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 31) true)
                  (Tree.witness (-96 / 41) true))
                (Tree.witness (-16 / 7) true)))
            (Tree.split
              (Tree.witness (-96 / 41) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-7 / 16) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 83) true)
                      (Tree.split
                        (Tree.witness (-192 / 85) true)
                        (Tree.split
                          (Tree.witness (192 / 31) true)
                          (Tree.witness (-107 / 192) true))))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (192 / 31) true))
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (6) true)))))
                (Tree.split
                  (Tree.witness (-95 / 192) true)
                  (Tree.witness (-192 / 83) true)))))
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRLLLLLRRLLR : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (0), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (0), (1 / 4)⟩ : Box) 1 cover5LLRRRRLLLLLRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRLLLLLRRLL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (0), (1 / 4)⟩ : Box) 0 = (⟨(-1 / 2), (-3 / 8), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (0), (1 / 4)⟩ : Box) 0 = (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (0), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (0), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRLLLLLRRLLL) (hr.symm ▸ cover5LLRRRRLLLLLRRLLR)

private def cover5LLRRRRLLLLLRRLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRLLLLLRRLR : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (1 / 4), (1 / 2)⟩ : Box) 0 cover5LLRRRRLLLLLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRLLLLLRRL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (0), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (0), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (0), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRLLLLLRRLL) (hr.symm ▸ cover5LLRRRRLLLLLRRLR)

private def cover5LLRRRRLLLLLRRRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-64 / 27) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 27) true)
            (Tree.split
              (Tree.witness (-192 / 83) true)
              (Tree.split
                (Tree.witness (192 / 29) true)
                (Tree.witness (-192 / 83) true))))
          (Tree.witness (-47 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 27) true)
            (Tree.split
              (Tree.witness (-96 / 41) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-12 / 5) true)
                    (Tree.witness (-7 / 32) true))
                  (Tree.witness (-192 / 77) true))
                (Tree.witness (-96 / 41) true))))
          (Tree.witness (-23 / 96) true)))
      (Tree.witness (-64 / 27) true)))

private theorem cover5LLRRRRLLLLLRRRLL : Exterior false true false (⟨(-1 / 2), (-3 / 8), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-3 / 8), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 1 cover5LLRRRRLLLLLRRRLLTree (by decide +kernel)

private def cover5LLRRRRLLLLLRRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-16 / 7) true)
          (Tree.split
            (Tree.witness (-15 / 64) true)
            (Tree.split
              (Tree.witness (-11 / 48) true)
              (Tree.witness (-192 / 85) true))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.witness (-64 / 27) true)
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.witness (-96 / 41) true))

private theorem cover5LLRRRRLLLLLRRRLRL : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-5 / 8), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-5 / 8), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 2 cover5LLRRRRLLLLLRRRLRLTree (by decide +kernel)

private def cover5LLRRRRLLLLLRRRLRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 31) true)
        (Tree.split
          (Tree.witness (-96 / 41) true)
          (Tree.witness (-49 / 192) true)))
      (Tree.witness (-16 / 7) true))
    (Tree.split
      (Tree.witness (32 / 5) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 83) true)
            (Tree.split
              (Tree.witness (-16 / 7) true)
              (Tree.witness (192 / 29) true)))
          (Tree.witness (32 / 5) true))
        (Tree.witness (-192 / 79) true))))

private theorem cover5LLRRRRLLLLLRRRLRRLLLL : Exterior false true false (⟨(-3 / 8), (-5 / 16), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 8), (-5 / 16), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) 1 cover5LLRRRRLLLLLRRRLRRLLLLTree (by decide +kernel)

private def cover5LLRRRRLLLLLRRRLRRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 83) true)
              (Tree.witness (32 / 5) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-11 / 48) true)
                (Tree.witness (-16 / 7) true))
              (Tree.witness (6) true)))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 83) true)
              (Tree.split
                (Tree.witness (6) true)
                (Tree.witness (-192 / 83) true)))
            (Tree.split
              (Tree.witness (-96 / 41) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 31) true)
                  (Tree.witness (17 / 96) false))
                (Tree.witness (-96 / 41) true))))
          (Tree.witness (-25 / 96) true)))
      (Tree.witness (-64 / 27) true))
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 29) true)
        (Tree.split
          (Tree.split
            (Tree.witness (6) true)
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 5) true)
                (Tree.split
                  (Tree.witness (192 / 31) true)
                  (Tree.split
                    (Tree.witness (17 / 96) false)
                    (Tree.witness (6) true))))
              (Tree.witness (32 / 5) true)))
          (Tree.witness (192 / 31) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 83) true)
              (Tree.witness (32 / 5) true))
            (Tree.split
              (Tree.split
                (Tree.witness (6) true)
                (Tree.witness (-16 / 7) true))
              (Tree.witness (6) true)))
          (Tree.witness (6) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 83) true)
              (Tree.split
                (Tree.witness (6) true)
                (Tree.witness (-192 / 83) true)))
            (Tree.split
              (Tree.witness (-96 / 41) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 31) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (64 / 11) true)
                      (Tree.witness (17 / 96) false))
                    (Tree.witness (6) true)))
                (Tree.witness (-64 / 27) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 27) true)
              (Tree.witness (6) true))
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 17) true)
                (Tree.witness (-96 / 41) true))
              (Tree.witness (96 / 17) true)))))))

private theorem cover5LLRRRRLLLLLRRRLRRLLLR : Exterior false true false (⟨(-5 / 16), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 16), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) 1 cover5LLRRRRLLLLLRRRLRRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRLLLLLRRRLRRLLL : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) 0 = (⟨(-3 / 8), (-5 / 16), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) 0 = (⟨(-5 / 16), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRLLLLLRRRLRRLLLL) (hr.symm ▸ cover5LLRRRRLLLLLRRRLRRLLLR)

private def cover5LLRRRRLLLLLRRRLRRLLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRLLLLLRRRLRRLLR : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (1 / 8), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (1 / 8), (1 / 4)⟩ : Box) 0 cover5LLRRRRLLLLLRRRLRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRLLLLLRRRLRRLL : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (0), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (0), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (0), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRLLLLLRRRLRRLLL) (hr.symm ▸ cover5LLRRRRLLLLLRRRLRRLLR)

private def cover5LLRRRRLLLLLRRRLRRLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-192 / 79) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 27) true)
              (Tree.witness (192 / 31) true))
            (Tree.split
              (Tree.split
                (Tree.witness (6) true)
                (Tree.witness (-96 / 41) true))
              (Tree.witness (6) true)))
          (Tree.witness (-43 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-37 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 31) true)
                  (Tree.witness (-13 / 64) true))
                (Tree.witness (-12 / 5) true)))
            (Tree.witness (35 / 192) false))
          (Tree.witness (-11 / 48) true)))
      (Tree.witness (-192 / 79) true)))

private theorem cover5LLRRRRLLLLLRRRLRRLRLL : Exterior false true false (⟨(-3 / 8), (-5 / 16), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 8), (-5 / 16), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) 1 cover5LLRRRRLLLLLRRRLRRLRLLTree (by decide +kernel)

private def cover5LLRRRRLLLLLRRRLRRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-12 / 5) true)
            (Tree.witness (11 / 64) false))
          (Tree.witness (-1 / 4) true))
        (Tree.witness (-13 / 64) true))
      (Tree.witness (-64 / 27) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (3 / 16) false)
                (Tree.witness (-12 / 5) true))
              (Tree.split
                (Tree.witness (37 / 192) false)
                (Tree.split
                  (Tree.witness (192 / 31) true)
                  (Tree.witness (17 / 96) false))))
            (Tree.witness (11 / 64) false))
          (Tree.split
            (Tree.witness (96 / 17) true)
            (Tree.split
              (Tree.witness (-23 / 96) true)
              (Tree.witness (6) true))))
        (Tree.split
          (Tree.witness (1 / 6) false)
          (Tree.witness (-43 / 192) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-12 / 5) true)
            (Tree.split
              (Tree.witness (-64 / 27) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (11 / 64) false)
                    (Tree.split
                      (Tree.witness (96 / 17) true)
                      (Tree.witness (11 / 64) false)))
                  (Tree.witness (1 / 6) false))
                (Tree.witness (-64 / 27) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 27) true)
              (Tree.split
                (Tree.witness (96 / 17) true)
                (Tree.witness (-12 / 5) true)))
            (Tree.split
              (Tree.witness (-192 / 79) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 11) true)
                  (Tree.split
                    (Tree.witness (3 / 16) false)
                    (Tree.witness (-47 / 192) true)))
                (Tree.witness (-192 / 79) true)))))
        (Tree.split
          (Tree.witness (35 / 192) false)
          (Tree.split
            (Tree.witness (-192 / 77) true)
            (Tree.split
              (Tree.witness (-192 / 79) true)
              (Tree.split
                (Tree.witness (3 / 16) false)
                (Tree.witness (-192 / 79) true))))))))

private theorem cover5LLRRRRLLLLLRRRLRRLRLR : Exterior false true false (⟨(-5 / 16), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 16), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) 1 cover5LLRRRRLLLLLRRRLRRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRLLLLLRRRLRRLRL : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) 0 = (⟨(-3 / 8), (-5 / 16), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) 0 = (⟨(-5 / 16), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRLLLLLRRRLRRLRLL) (hr.symm ▸ cover5LLRRRRLLLLLRRRLRRLRLR)

private def cover5LLRRRRLLLLLRRRLRRLRRTree : Tree :=
  (Tree.witness (-49 / 192) true)

private theorem cover5LLRRRRLLLLLRRRLRRLRR : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 0 cover5LLRRRRLLLLLRRRLRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRLLLLLRRRLRRLR : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (3 / 8), (1 / 2), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (3 / 8), (1 / 2), (0), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (3 / 8), (1 / 2), (0), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (3 / 8), (1 / 2), (0), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRLLLLLRRRLRRLRL) (hr.symm ▸ cover5LLRRRRLLLLLRRRLRRLRR)


private theorem cover5LLRRRRLLLLLRRRLRRL : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 3 = (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 3 = (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (3 / 8), (1 / 2), (0), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRLLLLLRRRLRRLL) (hr.symm ▸ cover5LLRRRRLLLLLRRRLRRLR)

private def cover5LLRRRRLLLLLRRRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-192 / 79) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.witness (-49 / 192) true)
            (Tree.witness (-50000000 / 18699419) true)))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-32 / 13) true)))))
    (Tree.witness (-48 / 19) true))

private theorem cover5LLRRRRLLLLLRRRLRRR : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 3 cover5LLRRRRLLLLLRRRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRLLLLLRRRLRR : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 2 = (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 2 = (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRLLLLLRRRLRRL) (hr.symm ▸ cover5LLRRRRLLLLLRRRLRRR)


private theorem cover5LLRRRRLLLLLRRRLR : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 1 = (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-5 / 8), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 1 = (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRLLLLLRRRLRL) (hr.symm ▸ cover5LLRRRRLLLLLRRRLRR)


private theorem cover5LLRRRRLLLLLRRRL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 0 = (⟨(-1 / 2), (-3 / 8), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 0 = (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRLLLLLRRRLL) (hr.symm ▸ cover5LLRRRRLLLLLRRRLR)

private def cover5LLRRRRLLLLLRRRRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRLLLLLRRRR : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) 0 cover5LLRRRRLLLLLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRLLLLLRRR : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRLLLLLRRRL) (hr.symm ▸ cover5LLRRRRLLLLLRRRR)


private theorem cover5LLRRRRLLLLLRR : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRLLLLLRRL) (hr.symm ▸ cover5LLRRRRLLLLLRRR)


private theorem cover5LLRRRRLLLLLR : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRLLLLLRL) (hr.symm ▸ cover5LLRRRRLLLLLRR)


private theorem cover5LLRRRRLLLLL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRLLLLLL) (hr.symm ▸ cover5LLRRRRLLLLLR)

public theorem cover5LLRRRRLLLLL_checked : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := cover5LLRRRRLLLLL
private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLLTree : Tree :=
  (Tree.witness (-60607241 / 100000000) true)

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (3 / 16), (7 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (3 / 16), (7 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLLTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLL_checked : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (3 / 16), (7 / 32)⟩ : Box) := cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLL
private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLLTree : Tree :=
  (Tree.witness (-50000000 / 18699419) true)

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) 2 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLLTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLL_checked : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) := cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLL
private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 18699419) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (15679283 / 100000000) false))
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
                          (Tree.witness (25000000 / 5300587) true))))
                    (Tree.witness (-50000000 / 18699419) true))
                  (Tree.witness (-50000000 / 18699419) true))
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
                  (Tree.witness (-50000000 / 18699419) true))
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
                        (Tree.split
                          (Tree.witness (-32 / 25) false)
                          (Tree.witness (25000000 / 5300587) true))
                        (Tree.split
                          (Tree.split
                            (Tree.witness (15679283 / 100000000) false)
                            (Tree.witness (-50000000 / 38852541) false))
                          (Tree.split
                            (Tree.witness (15679283 / 100000000) false)
                            (Tree.witness (-50000000 / 38852541) false)))))
                    (Tree.witness (15679283 / 100000000) false))))))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-50000000 / 38852541) false)))
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (-50000000 / 38852541) false)))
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
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false)))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (15 / 64), (31 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (15 / 64), (31 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLLTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLL_checked : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (15 / 64), (31 / 128)⟩ : Box) := cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (9 / 32), (5 / 16)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRRTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRR_checked : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (9 / 32), (5 / 16)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (5 / 16), (3 / 8)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLLRTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLR_checked : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (5 / 16), (3 / 8)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLLR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLLLTree : Tree :=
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
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-1638027 / 6250000) true)
                            (Tree.witness (25000000 / 5300587) true))
                          (Tree.split
                            (Tree.witness (-1638027 / 6250000) true)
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
                              (Tree.split
                                (Tree.witness (25000000 / 5300587) true)
                                (Tree.split
                                  (Tree.split
                                    (Tree.split
                                      (Tree.witness (-1638027 / 6250000) true)
                                      (Tree.witness (25000000 / 5300587) true))
                                    (Tree.split
                                      (Tree.witness (-1638027 / 6250000) true)
                                      (Tree.witness (25000000 / 5300587) true)))
                                  (Tree.witness (25000000 / 5300587) true))))
                            (Tree.witness (25000000 / 5300587) true)))
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.split
                              (Tree.witness (-1638027 / 6250000) true)
                              Tree.localLeaf)
                            (Tree.witness (25000000 / 5300587) true))
                          (Tree.split
                            (Tree.split
                              (Tree.witness (-1638027 / 6250000) true)
                              Tree.localLeaf)
                            (Tree.split
                              (Tree.witness (25000000 / 5300587) true)
                              Tree.localLeaf)))
                        (Tree.witness (-1638027 / 6250000) true))))
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.witness (25000000 / 5300587) true)))
    (Tree.witness (25000000 / 5300587) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLLL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (1 / 4), (17 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-25 / 96) true)
      (Tree.split
        (Tree.split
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
                        (Tree.witness (-50000000 / 18699419) true)
                        (Tree.witness (25000000 / 5300587) true)))
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (-25 / 96) true)))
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
                          (Tree.witness (-50000000 / 38852541) false))
                        (Tree.witness (25000000 / 5300587) true)))
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-50000000 / 38852541) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (-50000000 / 38852541) false))
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (-50000000 / 38852541) false))))
                    (Tree.witness (-1638027 / 6250000) true))))))
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.witness (25000000 / 5300587) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLLRLL : Exterior false true false (⟨(-3 / 16), (-47 / 256), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-47 / 256), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLLRLRLLTree : Tree :=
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
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLLRLRLL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (1 / 2), (129 / 256), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (1 / 2), (129 / 256), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLLRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLLRLRLRLLLTree : Tree :=
  (Tree.split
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
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                Tree.localLeaf)))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                Tree.localLeaf))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (15679283 / 100000000) false))
                Tree.localLeaf)))
          (Tree.witness (-1638027 / 6250000) true))))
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
                Tree.localLeaf)
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLLRLRLRLLL : Exterior false true false (⟨(-47 / 256), (-93 / 512), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (147 / 256), (1 / 4), (65 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-93 / 512), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (147 / 256), (1 / 4), (65 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLLRLRLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLLRLRLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (15679283 / 100000000) false))
                Tree.localLeaf))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                Tree.localLeaf)))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                Tree.localLeaf)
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
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLLRLRLRLLR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (147 / 256), (1 / 4), (65 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (147 / 256), (1 / 4), (65 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLLRLRLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLLRLRLRLL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (147 / 256), (1 / 4), (65 / 256)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (147 / 256), (1 / 4), (65 / 256)⟩ : Box) 0 = (⟨(-47 / 256), (-93 / 512), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (147 / 256), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (147 / 256), (1 / 4), (65 / 256)⟩ : Box) 0 = (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (147 / 256), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (147 / 256), (1 / 4), (65 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLLRLRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLLRLRLRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLLRLRLRLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLLRLRLRLR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLLRLRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLLRLRLRL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (147 / 256), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (147 / 256), (1 / 4), (33 / 128)⟩ : Box) 4 = (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (147 / 256), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (147 / 256), (1 / 4), (33 / 128)⟩ : Box) 4 = (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (147 / 256), (1 / 4), (33 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLLRLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLLRLRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLLRLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    Tree.localLeaf))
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
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (15679283 / 100000000) false))
                    Tree.localLeaf)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true)))))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false)))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLLRLRLRR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (147 / 256), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (147 / 256), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLLRLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLLRLRLR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) 3 = (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (147 / 256), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) 3 = (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (147 / 256), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLLRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLLRLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLLRLRL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) 2 = (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (1 / 2), (129 / 256), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) 2 = (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLLRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLLRLRRTree : Tree :=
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
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLLRLRR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLLRLR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) 1 = (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) 1 = (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLLRL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) 0 = (⟨(-3 / 16), (-47 / 256), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) 0 = (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLLRRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLLRR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLLR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 4 = (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 4 = (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 3 = (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 3 = (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLLR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLL_checked : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRLLLLTree : Tree :=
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
                (Tree.witness (-192 / 149) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.witness (25000000 / 5300587) true)))
    (Tree.witness (25000000 / 5300587) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRLLLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-97 / 256), (-193 / 512), (33 / 64), (265 / 512), (75 / 128), (301 / 512), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-97 / 256), (-193 / 512), (33 / 64), (265 / 512), (75 / 128), (301 / 512), (67 / 256), (17 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (-192 / 149) false)))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (192 / 41) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (5 / 32) false)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-50000000 / 38852541) false))))
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (192 / 41) true)
                      (Tree.split
                        (Tree.witness (-192 / 149) false)
                        (Tree.witness (192 / 41) true))))
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.witness (192 / 41) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.split
                          (Tree.witness (-192 / 149) false)
                          (Tree.witness (15679283 / 100000000) false)))
                      (Tree.witness (15679283 / 100000000) false)))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.witness (192 / 41) true)
                      (Tree.witness (15679283 / 100000000) false))))))))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (15679283 / 100000000) false))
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
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRLLLR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-97 / 256), (-193 / 512), (33 / 64), (265 / 512), (301 / 512), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-97 / 256), (-193 / 512), (33 / 64), (265 / 512), (301 / 512), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRLLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-97 / 256), (-193 / 512), (33 / 64), (265 / 512), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-97 / 256), (-193 / 512), (33 / 64), (265 / 512), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 3 = (⟨(-23 / 128), (-91 / 512), (-97 / 256), (-193 / 512), (33 / 64), (265 / 512), (75 / 128), (301 / 512), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-97 / 256), (-193 / 512), (33 / 64), (265 / 512), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 3 = (⟨(-23 / 128), (-91 / 512), (-97 / 256), (-193 / 512), (33 / 64), (265 / 512), (301 / 512), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-97 / 256), (-193 / 512), (33 / 64), (265 / 512), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (192 / 41) true))
            (Tree.witness (-192 / 149) false))
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.witness (-50000000 / 38852541) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 149) false)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true))))))
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRLLRL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (67 / 256), (17 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRLLRRTree : Tree :=
  (Tree.split
    (Tree.witness (-192 / 149) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-50000000 / 38852541) false)))
      (Tree.split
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
                    (Tree.witness (192 / 41) true)
                    (Tree.witness (-192 / 149) false))
                  (Tree.witness (192 / 41) true)))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-192 / 149) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.split
                        (Tree.witness (-192 / 149) false)
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.witness (-50000000 / 38852541) false))))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-50000000 / 38852541) false)))))
            (Tree.witness (-192 / 149) false)))
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (-48 / 37) false))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRLLRR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (301 / 512), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (301 / 512), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRLLR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 3 = (⟨(-23 / 128), (-91 / 512), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 3 = (⟨(-23 / 128), (-91 / 512), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (301 / 512), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-97 / 256), (-193 / 512), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-97 / 256), (-193 / 512), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 2 = (⟨(-23 / 128), (-91 / 512), (-97 / 256), (-193 / 512), (33 / 64), (265 / 512), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-97 / 256), (-193 / 512), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 2 = (⟨(-23 / 128), (-91 / 512), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-97 / 256), (-193 / 512), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRLR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-193 / 512), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-193 / 512), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 1 = (⟨(-23 / 128), (-91 / 512), (-97 / 256), (-193 / 512), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 1 = (⟨(-23 / 128), (-91 / 512), (-193 / 512), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRLR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRL_checked : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRL
private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-48 / 37) false))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.witness (-64 / 49) false))
                  (Tree.witness (25000000 / 5300587) true))))))
        (Tree.witness (25000000 / 5300587) true)))
    (Tree.witness (192 / 41) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLRLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (5 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (32 / 7) true)
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.witness (32 / 7) true)))
      (Tree.witness (-192 / 149) false))
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.witness (-48 / 37) false)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLRLRLL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLRLRLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-48 / 37) false))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (192 / 41) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))))))
        (Tree.witness (192 / 41) true)))
    (Tree.witness (32 / 7) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLRLRLRLLL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (19 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLRLRLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLRLRLRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.witness (-64 / 49) false))
        (Tree.witness (-50000000 / 38852541) false))
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.witness (-192 / 149) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-119 / 192) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (32 / 7) true)))
                  (Tree.witness (-5 / 8) true))
                (Tree.witness (-5 / 8) true)))
            (Tree.witness (32 / 7) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-5 / 8) true)
                      (Tree.split
                        (Tree.witness (-48 / 37) false)
                        (Tree.witness (-119 / 192) true)))
                    (Tree.witness (29 / 192) false))
                  (Tree.witness (-119 / 192) true))
                (Tree.witness (-119 / 192) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.witness (-48 / 37) false))
                (Tree.witness (192 / 41) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-48 / 37) false)
                      (Tree.witness (32 / 7) true))
                    (Tree.split
                      (Tree.witness (-48 / 37) false)
                      (Tree.split
                        (Tree.witness (-64 / 49) false)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (32 / 7) true)
                            (Tree.witness (-48 / 37) false))
                          (Tree.witness (32 / 7) true))))))
                (Tree.witness (32 / 7) true)))))
        (Tree.witness (-64 / 49) false))
      (Tree.split
        (Tree.witness (32 / 7) true)
        (Tree.witness (-64 / 49) false))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLRLRLRLLRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLRLRLRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLRLRLRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 41) true)
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
      (Tree.split
        (Tree.witness (32 / 7) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.witness (-64 / 49) false))
                (Tree.witness (192 / 41) true)))
            (Tree.witness (32 / 7) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 49) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.split
                      (Tree.witness (-64 / 49) false)
                      (Tree.witness (-1638027 / 6250000) true)))
                  (Tree.witness (-48 / 37) false))
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.witness (-64 / 49) false))))
            (Tree.witness (-13 / 48) true))))
      (Tree.witness (192 / 41) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLRLRLRLLRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLRLRLRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLRLRLRLLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLRLRLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLRLRLRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLRLRLRLL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 3 = (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 3 = (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLRLRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLRLRLRLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLRLRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-48 / 37) false)
      (Tree.split
        (Tree.witness (-64 / 49) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.witness (32 / 7) true)))
            (Tree.witness (-48 / 37) false))
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.witness (-48 / 37) false)))))
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.witness (-48 / 37) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.split
                  (Tree.witness (-48 / 37) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-48 / 37) false))
                    (Tree.witness (32 / 7) true))))
              (Tree.witness (-64 / 49) false))
            (Tree.witness (-48 / 37) false))
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.witness (32 / 7) true)))
            (Tree.witness (-48 / 37) false))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLRLRLRLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLRLRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLRLRLRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-45 / 128), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-45 / 128), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 2 = (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-45 / 128), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 2 = (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-45 / 128), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLRLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLRLRLRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLRLRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (192 / 41) true)
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (32 / 7) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLRLRLRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-45 / 128), (-11 / 32), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-45 / 128), (-11 / 32), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLRLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLRLRLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 1 = (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-45 / 128), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 1 = (⟨(-23 / 128), (-11 / 64), (-45 / 128), (-11 / 32), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLRLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLRLRL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 0 = (⟨(-3 / 16), (-23 / 128), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 0 = (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLRLRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.split
            (Tree.witness (-64 / 49) false)
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-13 / 48) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (32 / 7) true))
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.witness (32 / 7) true)))
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLRLRR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLRLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 4 = (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 4 = (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLRL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 3 = (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 3 = (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-48 / 37) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.witness (192 / 41) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-48 / 37) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (32 / 7) true)
                      (Tree.witness (-48 / 37) false))
                    (Tree.witness (32 / 7) true)))
                (Tree.witness (-9 / 32) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (-48 / 37) false)
                  (Tree.split
                    (Tree.witness (-55 / 192) true)
                    (Tree.witness (192 / 41) true))))
              (Tree.witness (-48 / 37) false)))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-64 / 49) false))))))
    (Tree.split
      (Tree.witness (-192 / 149) false)
      (Tree.split
        (Tree.witness (-64 / 49) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 49) false)
                (Tree.witness (-9 / 32) true))
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.witness (-53 / 192) true)))
            (Tree.witness (-48 / 37) false))
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.split
                (Tree.witness (-64 / 49) false)
                (Tree.witness (32 / 7) true)))
            (Tree.witness (-48 / 37) false))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLRR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 2 = (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 2 = (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLRR)

public theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLR_checked : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLR
private def cover5LLRRRRRRRLRLLRRRRRLRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-7 / 24) true)
          (Tree.witness (-48 / 17) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-7 / 24) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-127 / 192) true)
                        (Tree.witness (-59 / 192) true))
                      (Tree.witness (-96 / 71) false)))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-127 / 192) true)
                        (Tree.witness (-19 / 64) true))
                      (Tree.split
                        (Tree.witness (-127 / 192) true)
                        (Tree.witness (-19 / 64) true)))
                    (Tree.witness (-31 / 48) true)))
                (Tree.split
                  (Tree.witness (13 / 96) false)
                  (Tree.witness (-21 / 32) true)))
              (Tree.witness (-59 / 192) true))
            (Tree.split
              (Tree.witness (13 / 96) false)
              (Tree.witness (-29 / 96) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 145) false)
                (Tree.witness (-43 / 64) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-5 / 16) true)
                  (Tree.split
                    (Tree.witness (-29 / 96) true)
                    (Tree.witness (-4 / 3) false)))
                (Tree.split
                  (Tree.witness (-59 / 192) true)
                  (Tree.split
                    (Tree.witness (-19 / 64) true)
                    (Tree.witness (-2 / 3) true)))))
            (Tree.split
              (Tree.witness (-96 / 71) false)
              (Tree.split
                (Tree.witness (-7 / 24) true)
                (Tree.split
                  (Tree.witness (-59 / 192) true)
                  (Tree.split
                    (Tree.witness (-19 / 64) true)
                    (Tree.witness (-21 / 32) true))))))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (11 / 96) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-125 / 192) true)
              (Tree.witness (-5 / 16) true))
            (Tree.witness (1 / 8) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-127 / 192) true)
              (Tree.split
                (Tree.witness (-19 / 64) true)
                (Tree.witness (11 / 96) false)))
            (Tree.witness (11 / 96) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-29 / 96) true)
                  (Tree.witness (-43 / 64) true))
                (Tree.witness (-43 / 64) true)))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-29 / 96) true)
                  (Tree.witness (-2 / 3) true))
                (Tree.witness (-2 / 3) true)))))))
    (Tree.witness (-31 / 96) true))

private theorem cover5LLRRRRRRRLRLLRRRRRLRLLLL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (3 / 8), (1 / 2)⟩ : Box) 4 cover5LLRRRRRRRLRLLRRRRRLRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRRRRLRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (-192 / 67) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (11 / 96) false))
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 8) false)
              (Tree.split
                (Tree.witness (-7 / 24) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-19 / 64) true)
                    (Tree.witness (-96 / 71) false)))))
            (Tree.witness (25 / 192) false))))
      (Tree.witness (11 / 96) false))
    (Tree.witness (-61 / 192) true))

private theorem cover5LLRRRRRRRLRLLRRRRRLRLLLR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 4 cover5LLRRRRRRRLRLLRRRRRLRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRRRRLRLLL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (5 / 8), (11 / 16), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (5 / 8), (11 / 16), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (5 / 8), (11 / 16), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (5 / 8), (11 / 16), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLRRRRRLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRRRRLRLLLR)

private def cover5LLRRRRRRRLRLLRRRRRLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 143) false)
        (Tree.split
          (Tree.witness (-48 / 17) true)
          (Tree.witness (-65 / 96) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-1 / 3) true)
          (Tree.split
            (Tree.witness (-61 / 192) true)
            (Tree.witness (-32 / 11) true)))
        (Tree.split
          (Tree.witness (-21 / 64) true)
          (Tree.split
            (Tree.witness (-59 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-23 / 64) true))
              (Tree.split
                (Tree.witness (-2 / 3) true)
                (Tree.witness (-11 / 32) true)))))))
    (Tree.split
      (Tree.split
        (Tree.witness (-4 / 3) false)
        (Tree.split
          (Tree.witness (-48 / 17) true)
          (Tree.witness (-2 / 3) true)))
      (Tree.split
        (Tree.witness (-19 / 64) true)
        (Tree.split
          (Tree.witness (-61 / 192) true)
          (Tree.split
            (Tree.witness (-59 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-127 / 192) true)
                (Tree.witness (-1 / 3) true))
              (Tree.split
                (Tree.witness (-48 / 35) false)
                (Tree.witness (-21 / 64) true))))))))

private theorem cover5LLRRRRRRRLRLLRRRRRLRLLR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (11 / 16), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (11 / 16), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 3 cover5LLRRRRRRRLRLLRRRRRLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRRRRLRLL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (5 / 8), (11 / 16), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (11 / 16), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLRRRRRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRRRRLRLLR)

public theorem cover5LLRRRRRRRLRLLRRRRRLRLL_checked : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := cover5LLRRRRRRRLRLLRRRRRLRLL
private def cover6LRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (8 / 5) false)
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 61) false)
            (Tree.split
              (Tree.witness (-64 / 35) false)
              (Tree.witness (-1) true)))
          (Tree.witness (64 / 45) false)))
      (Tree.witness (192 / 125) false))
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 127) false)
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.split
            (Tree.witness (24 / 17) false)
            (Tree.split
              (Tree.witness (48 / 35) false)
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (24 / 17) false))))))
      (Tree.split
        (Tree.witness (192 / 121) false)
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 121) false)
            (Tree.split
              (Tree.witness (192 / 125) false)
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (192 / 125) false))))
          (Tree.witness (192 / 131) false)))))

private theorem cover6LRLLLL : Exterior false false true (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false false true (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 cover6LRLLLLTree (by decide +kernel)

private def cover6LRLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (96 / 59) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-59 / 64) true)
              (Tree.witness (48 / 29) false))
            (Tree.witness (-1) true)))
        (Tree.witness (64 / 45) false))
      (Tree.split
        (Tree.witness (-24 / 13) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 103) false)
              (Tree.split
                (Tree.witness (192 / 127) false)
                (Tree.witness (-192 / 101) false)))
            (Tree.witness (-192 / 91) false))
          (Tree.witness (-2) false))))
    (Tree.split
      (Tree.witness (48 / 31) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 113) false)
                (Tree.witness (-24 / 13) false))
              (Tree.witness (96 / 59) false))
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 39) false)
                (Tree.witness (-1) true))
              (Tree.witness (96 / 61) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (8 / 5) false)
                (Tree.witness (-1) true))
              (Tree.split
                (Tree.witness (64 / 39) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-49 / 192) true)
                    (Tree.witness (-1) true))
                  (Tree.split
                    (Tree.witness (8 / 5) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1) true)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (-1) true))))))
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.split
                (Tree.witness (192 / 121) false)
                (Tree.witness (-1) true)))))
        (Tree.split
          (Tree.witness (192 / 131) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 43) false)
                (Tree.witness (-192 / 95) false))
              (Tree.witness (192 / 133) false))
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 65) false)
                (Tree.witness (-96 / 47) false))
              (Tree.witness (192 / 133) false)))))))

private theorem cover6LRLLLRL : Exterior false false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 cover6LRLLLRLTree (by decide +kernel)

private def cover6LRLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-1) true)
        (Tree.split
          (Tree.witness (96 / 67) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (19 / 48) false)
                (Tree.witness (-1) true))
              (Tree.witness (16 / 11) false))
            (Tree.split
              (Tree.split
                (Tree.witness (37 / 96) false)
                (Tree.witness (-1) true))
              (Tree.split
                (Tree.witness (77 / 192) false)
                (Tree.witness (-1) true))))))
      (Tree.split
        (Tree.witness (-1) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.split
                (Tree.witness (16 / 11) false)
                (Tree.witness (-1) true)))
            (Tree.witness (-1) true))
          (Tree.witness (-1) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 119) false)
          (Tree.split
            (Tree.witness (96 / 61) false)
            (Tree.witness (96 / 25) true)))
        (Tree.witness (192 / 131) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.witness (192 / 133) false))
            (Tree.witness (-1) true))
          (Tree.witness (-1) true))
        (Tree.split
          (Tree.witness (48 / 35) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 133) false)
                (Tree.witness (-1) true))
              (Tree.witness (24 / 17) false))
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.witness (96 / 73) false)))))))

private theorem cover6LRLLLRR : Exterior false false true (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false false true (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 cover6LRLLLRRTree (by decide +kernel)


private theorem cover6LRLLLR : Exterior false false true (⟨(-1 / 2), (0), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(-1 / 2), (0), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover6LRLLLRL) (hr.symm ▸ cover6LRLLLRR)


private theorem cover6LRLLL : Exterior false false true (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(-1 / 2), (0), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover6LRLLLL) (hr.symm ▸ cover6LRLLLR)

private def cover6LRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 151) false)
        (Tree.witness (96 / 83) false))
      (Tree.witness (32 / 25) false))
    (Tree.witness (96 / 79) false))

private theorem cover6LRLLRL : Exterior false false true (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false false true (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 cover6LRLLRLTree (by decide +kernel)

private def cover6LRLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 143) false)
        (Tree.witness (21 / 64) false))
      (Tree.split
        (Tree.split
          (Tree.witness (55 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (59 / 192) false)
                (Tree.witness (-3 / 4) true))
              (Tree.witness (192 / 155) false))
            (Tree.witness (7 / 24) false)))
        (Tree.witness (9 / 32) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (24 / 19) false)
              (Tree.witness (-192 / 19) true))
            (Tree.witness (192 / 157) false))
          (Tree.witness (192 / 155) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 95) false)
                (Tree.witness (55 / 192) false))
              (Tree.witness (-48 / 23) false))
            (Tree.split
              (Tree.witness (31 / 96) false)
              (Tree.witness (-96 / 41) false)))
          (Tree.split
            (Tree.witness (-12 / 5) false)
            (Tree.split
              (Tree.witness (32 / 25) false)
              (Tree.witness (-50000000 / 18699419) false)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 41) false)
                (Tree.split
                  (Tree.witness (-24) true)
                  (Tree.witness (49 / 192) false)))
              (Tree.witness (-16) true))
            (Tree.split
              (Tree.witness (53 / 192) false)
              (Tree.witness (-32) true)))
          (Tree.witness (192 / 167) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (49 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 5) true)
                  (Tree.witness (13 / 48) false))
                (Tree.split
                  (Tree.witness (-192 / 7) true)
                  (Tree.witness (15 / 64) false))))
            (Tree.witness (17 / 64) false))
          (Tree.split
            (Tree.split
              (Tree.witness (7 / 24) false)
              (Tree.split
                (Tree.witness (-50000000 / 18699419) false)
                (Tree.split
                  (Tree.witness (1) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-155 / 192) true)
                      (Tree.witness (47 / 192) false))
                    (Tree.witness (-192 / 77) false)))))
            (Tree.split
              (Tree.witness (17 / 64) false)
              (Tree.split
                (Tree.witness (-50000000 / 18699419) false)
                (Tree.split
                  (Tree.witness (191 / 192) false)
                  (Tree.witness (49 / 192) false)))))))))

private theorem cover6LRLLRRLL : Exterior false false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 cover6LRLLRRLLTree (by decide +kernel)

private def cover6LRLLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (32 / 23) false)
      (Tree.split
        (Tree.witness (192 / 143) false)
        (Tree.witness (49 / 192) false)))
    (Tree.split
      (Tree.split
        (Tree.witness (96 / 73) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 49) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (4 / 3) false)
                  (Tree.witness (-192 / 85) false))
                (Tree.split
                  (Tree.witness (64 / 51) false)
                  (Tree.witness (49 / 192) false))))
            (Tree.witness (48 / 37) false))
          (Tree.witness (192 / 151) false)))
      (Tree.split
        (Tree.witness (32 / 27) false)
        (Tree.split
          (Tree.witness (11 / 48) false)
          (Tree.witness (96 / 83) false)))))

private theorem cover6LRLLRRLR : Exterior false false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) 3 cover6LRLLRRLRTree (by decide +kernel)


private theorem cover6LRLLRRL : Exterior false false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover6LRLLRRLL) (hr.symm ▸ cover6LRLLRRLR)

private def cover6LRLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (96 / 73) false)
          (Tree.witness (65 / 192) false))
        (Tree.split
          (Tree.witness (64 / 55) false)
          (Tree.witness (7 / 24) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 157) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 157) false)
                (Tree.witness (-50000000 / 18699419) false))
              (Tree.witness (6 / 5) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (6 / 5) false))
                (Tree.witness (-50000000 / 18699419) false))
              (Tree.split
                (Tree.witness (96 / 77) false)
                (Tree.witness (-50000000 / 18699419) false)))))
        (Tree.witness (192 / 175) false)))
    (Tree.witness (48 / 41) false))

private theorem cover6LRLLRRR : Exterior false false true (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false false true (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 cover6LRLLRRRTree (by decide +kernel)


private theorem cover6LRLLRR : Exterior false false true (⟨(-1 / 2), (0), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(-1 / 2), (0), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover6LRLLRRL) (hr.symm ▸ cover6LRLLRRR)


private theorem cover6LRLLR : Exterior false false true (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(-1 / 2), (0), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover6LRLLRL) (hr.symm ▸ cover6LRLLRR)


private theorem cover6LRLL : Exterior false false true (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover6LRLLL) (hr.symm ▸ cover6LRLLR)

private def cover6LRLRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.split
              (Tree.witness (-96 / 95) true)
              (Tree.witness (-192 / 181) true)))
          (Tree.witness (48 / 29) false))
        (Tree.witness (-1) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-24 / 23) true)
          (Tree.split
            (Tree.witness (-96 / 95) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-1) true))
                (Tree.witness (-32 / 31) true))
              (Tree.witness (-96 / 89) true))))
        (Tree.witness (-1) true)))
    (Tree.witness (-192 / 89) false))

private theorem cover6LRLRLLLLL : Exterior false false true (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) :=
  check_sound false false true (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) 4 cover6LRLRLLLLLTree (by decide +kernel)

private def cover6LRLRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-24) true)
          (Tree.witness (96 / 55) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 95) true)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 103) false)
                (Tree.split
                  (Tree.witness (-48) true)
                  (Tree.witness (-1) true)))
              (Tree.witness (-96 / 89) true)))
          (Tree.split
            (Tree.witness (-32 / 31) true)
            (Tree.witness (192 / 115) false))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 7) true)
                (Tree.witness (-192 / 97) false))
              (Tree.witness (-192 / 97) false))
            (Tree.witness (-64) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (16 / 9) false)
                (Tree.witness (-53 / 192) true))
              (Tree.split
                (Tree.witness (192 / 121) false)
                (Tree.witness (-192 / 89) false)))
            (Tree.split
              (Tree.witness (192 / 103) false)
              (Tree.split
                (Tree.witness (-64) true)
                (Tree.split
                  (Tree.witness (-1 / 3) true)
                  (Tree.split
                    (Tree.witness (-192 / 89) false)
                    (Tree.witness (-31 / 96) true)))))))
        (Tree.split
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192) true)
                  (Tree.witness (-1) true))
                (Tree.witness (-64 / 63) true))
              (Tree.witness (-16 / 15) true)))
          (Tree.split
            (Tree.witness (-192 / 187) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 17) false)
                  (Tree.witness (-64 / 63) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 185) true)
                    (Tree.witness (192 / 109) false))
                  (Tree.witness (-96 / 95) true)))
              (Tree.witness (-96 / 89) true))))))
    (Tree.split
      (Tree.split
        (Tree.witness (-64 / 5) true)
        (Tree.split
          (Tree.witness (-192 / 83) false)
          (Tree.split
            (Tree.witness (-192 / 169) true)
            (Tree.split
              (Tree.witness (-48 / 43) true)
              (Tree.witness (-192 / 83) false)))))
      (Tree.split
        (Tree.witness (-24) true)
        (Tree.witness (-96 / 43) false))))

private theorem cover6LRLRLLLLR : Exterior false false true (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) :=
  check_sound false false true (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) 4 cover6LRLRLLLLRTree (by decide +kernel)


private theorem cover6LRLRLLLL : Exterior false false true (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover6LRLRLLLLL) (hr.symm ▸ cover6LRLRLLLLR)

private def cover6LRLRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (48 / 29) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 29) false)
              (Tree.witness (96 / 59) false))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.witness (-192 / 187) true)
            (Tree.witness (192 / 121) false))))
      (Tree.split
        (Tree.witness (3 / 2) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 43) false)
              (Tree.split
                (Tree.witness (32 / 21) false)
                (Tree.witness (-96 / 43) false)))
            (Tree.witness (192 / 127) false))
          (Tree.witness (24 / 17) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 113) false)
        (Tree.split
          (Tree.witness (-29 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 19) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-96 / 89) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 35) false)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-192 / 185) true)
                      (Tree.witness (-1638027 / 6250000) true))))
                (Tree.split
                  (Tree.witness (12 / 7) false)
                  (Tree.split
                    (Tree.witness (-61 / 192) true)
                    (Tree.witness (-96 / 89) true)))))
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.split
        (Tree.witness (96 / 65) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 59) false)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-16 / 7) false)))
                (Tree.witness (-192 / 13) true))
              (Tree.split
                (Tree.witness (96 / 61) false)
                (Tree.witness (-64 / 3) true)))
            (Tree.witness (96 / 65) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 55) true)
              (Tree.split
                (Tree.witness (-96 / 83) true)
                (Tree.witness (-50000000 / 18699419) false)))
            (Tree.witness (192 / 131) false))))))

private theorem cover6LRLRLLLR : Exterior false false true (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false false true (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 cover6LRLRLLLRTree (by decide +kernel)


private theorem cover6LRLRLLL : Exterior false false true (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover6LRLRLLLL) (hr.symm ▸ cover6LRLRLLLR)

private def cover6LRLRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (-64 / 57) true)
    (Tree.split
      (Tree.split
        (Tree.witness (-64 / 61) true)
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 133) false)
            (Tree.witness (-12 / 11) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-16 / 15) true)
              (Tree.witness (192 / 133) false))
            (Tree.witness (-12 / 11) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 181) true)
              (Tree.witness (96 / 59) false))
            (Tree.witness (-64 / 57) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 91) true)
              (Tree.split
                (Tree.witness (-9 / 32) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (192 / 119) false)
                    (Tree.witness (-61 / 192) true)))))
            (Tree.witness (-48 / 43) true)))
        (Tree.witness (-50000000 / 38852541) true))))

private theorem cover6LRLRLLR : Exterior false false true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false false true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 cover6LRLRLLRTree (by decide +kernel)


private theorem cover6LRLRLL : Exterior false false true (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover6LRLRLLL) (hr.symm ▸ cover6LRLRLLR)

private def cover6LRLRLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-192 / 95) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 101) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-59 / 192) true)
                    (Tree.witness (-48 / 23) false))
                  (Tree.witness (-192 / 95) false))
                (Tree.witness (-2) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-192 / 95) false))
              (Tree.witness (-29 / 96) true)))
          (Tree.witness (-64 / 61) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-2) false)
            (Tree.witness (-19 / 64) true))
          (Tree.witness (-1) true)))
      (Tree.witness (-192 / 89) false)))

private theorem cover6LRLRLRLL : Exterior false false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 cover6LRLRLRLLTree (by decide +kernel)

private def cover6LRLRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-48 / 25) false))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.witness (-192 / 191) true)
            (Tree.split
              (Tree.witness (-24 / 23) true)
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 187) true)
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.witness (-192 / 187) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 91) false)
            (Tree.split
              (Tree.witness (192 / 133) false)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (96 / 67) false)
                  (Tree.witness (-192 / 85) false)))))
          (Tree.split
            (Tree.witness (-192 / 91) false)
            (Tree.split
              (Tree.witness (192 / 133) false)
              (Tree.split
                (Tree.witness (-96 / 85) true)
                (Tree.witness (-192 / 85) false)))))
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 31) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 31) false)
                (Tree.witness (-24 / 11) false))
              (Tree.witness (-67 / 192) true)))
          (Tree.witness (-24 / 11) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 61) true)
              (Tree.split
                (Tree.witness (-7 / 24) true)
                (Tree.witness (-59 / 192) true)))
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-24 / 23) true)
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 43) false)
              (Tree.split
                (Tree.witness (-35 / 96) true)
                (Tree.witness (-50000000 / 18699419) false)))
            (Tree.witness (-3 / 8) true))
          (Tree.split
            (Tree.witness (-192 / 161) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-11 / 32) true)
                (Tree.witness (-50000000 / 18699419) false))
              (Tree.split
                (Tree.witness (-35 / 96) true)
                (Tree.split
                  (Tree.witness (24 / 17) false)
                  (Tree.witness (-50000000 / 18699419) false))))))
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 43) false)
            (Tree.witness (-25 / 64) true))
          (Tree.split
            (Tree.witness (-50000000 / 18699419) false)
            (Tree.split
              (Tree.witness (-48 / 41) true)
              (Tree.witness (-73 / 192) true)))))))

private theorem cover6LRLRLRLR : Exterior false false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 cover6LRLRLRLRTree (by decide +kernel)


private theorem cover6LRLRLRL : Exterior false false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover6LRLRLRLL) (hr.symm ▸ cover6LRLRLRLR)

private def cover6LRLRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (-64 / 59) true)
    (Tree.split
      (Tree.witness (-96 / 85) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 185) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-96 / 89) true))
          (Tree.witness (-96 / 91) true))
        (Tree.witness (-50000000 / 38852541) true))))

private theorem cover6LRLRLRR : Exterior false false true (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false false true (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 cover6LRLRLRRTree (by decide +kernel)


private theorem cover6LRLRLR : Exterior false false true (⟨(-1 / 2), (0), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(-1 / 2), (0), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover6LRLRLRL) (hr.symm ▸ cover6LRLRLRR)


private theorem cover6LRLRL : Exterior false false true (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(-1 / 2), (0), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover6LRLRLL) (hr.symm ▸ cover6LRLRLR)

private def cover6LRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-96 / 7) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 151) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 19) true)
                (Tree.witness (64 / 49) false))
              (Tree.witness (192 / 151) false)))
          (Tree.witness (96 / 91) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 13) true)
              (Tree.split
                (Tree.witness (-50000000 / 18699419) false)
                (Tree.witness (48 / 35) false)))
            (Tree.split
              (Tree.witness (-24) true)
              (Tree.split
                (Tree.witness (-50000000 / 18699419) false)
                (Tree.witness (192 / 151) false))))
          (Tree.witness (-24) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 163) false)
            (Tree.witness (-50000000 / 18699419) false))
          (Tree.witness (173 / 192) false))
        (Tree.split
          (Tree.witness (-50000000 / 18699419) false)
          (Tree.witness (-96 / 5) true)))
      (Tree.split
        (Tree.witness (192 / 163) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 145) true)
            (Tree.split
              (Tree.witness (-192 / 71) false)
              (Tree.witness (-50000000 / 38852541) true)))
          (Tree.witness (47 / 48) false)))))

private theorem cover6LRLRRL : Exterior false false true (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false false true (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 cover6LRLRRLTree (by decide +kernel)

private def cover6LRLRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 18699419) false)
      (Tree.split
        (Tree.witness (-64 / 3) true)
        (Tree.split
          (Tree.witness (-32) true)
          (Tree.witness (-50000000 / 18699419) false))))
    (Tree.witness (-50000000 / 18699419) false))

private theorem cover6LRLRRRLL : Exterior false false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 3 cover6LRLRRRLLTree (by decide +kernel)

private def cover6LRLRRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 43) false)
              (Tree.witness (192 / 163) false))
            (Tree.witness (-50000000 / 18699419) false))
          (Tree.split
            (Tree.witness (48 / 37) false)
            (Tree.split
              (Tree.split
                (Tree.witness (4 / 3) false)
                (Tree.witness (-64 / 27) false))
              (Tree.witness (192 / 163) false))))
        (Tree.split
          (Tree.witness (-50000000 / 18699419) false)
          (Tree.witness (192 / 151) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 49) false)
                (Tree.witness (-12 / 5) false))
              (Tree.split
                (Tree.witness (192 / 155) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) false)
                    (Tree.witness (192 / 155) false))
                  (Tree.witness (-50000000 / 18699419) false))))
            (Tree.witness (-50000000 / 18699419) false)))
        (Tree.witness (-50000000 / 18699419) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-24) true)
          (Tree.witness (16 / 15) false))
        (Tree.witness (96 / 89) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-24) true)
                  (Tree.witness (-50000000 / 18699419) false))
                (Tree.witness (-50000000 / 18699419) false))
              (Tree.split
                (Tree.witness (-96) true)
                (Tree.witness (5 / 24) false)))
            (Tree.witness (-50000000 / 18699419) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 163) false)
                (Tree.witness (7 / 32) false))
              (Tree.witness (19 / 96) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) false)
                    (Tree.witness (48 / 43) false))
                  (Tree.witness (-50000000 / 18699419) false))
                (Tree.witness (-192 / 71) false))
              (Tree.split
                (Tree.witness (-192) true)
                (Tree.split
                  (Tree.witness (35 / 192) false)
                  (Tree.witness (-64 / 23) false))))))
        (Tree.split
          (Tree.witness (-50000000 / 18699419) false)
          (Tree.split
            (Tree.witness (47 / 48) false)
            (Tree.witness (-96 / 35) false))))))

private theorem cover6LRLRRRLRL : Exterior false false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) :=
  check_sound false false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) 4 cover6LRLRRRLRLTree (by decide +kernel)

private def cover6LRLRRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 25) false)
              (Tree.witness (-64 / 3) true))
            (Tree.split
              (Tree.witness (-77 / 192) true)
              (Tree.witness (-48 / 17) false))))
        (Tree.witness (-50000000 / 18699419) false))
      (Tree.witness (-50000000 / 18699419) false))
    (Tree.split
      (Tree.witness (-192 / 5) true)
      (Tree.witness (-32 / 11) false)))

private theorem cover6LRLRRRLRR : Exterior false false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) :=
  check_sound false false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) 4 cover6LRLRRRLRRTree (by decide +kernel)


private theorem cover6LRLRRRLR : Exterior false false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover6LRLRRRLRL) (hr.symm ▸ cover6LRLRRRLRR)


private theorem cover6LRLRRRL : Exterior false false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover6LRLRRRLL) (hr.symm ▸ cover6LRLRRRLR)

private def cover6LRLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 18699419) false)
        (Tree.split
          (Tree.witness (181 / 192) false)
          (Tree.witness (-50000000 / 18699419) false)))
      (Tree.witness (-50000000 / 18699419) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) false)
              (Tree.witness (24 / 19) false))
            (Tree.split
              (Tree.witness (-50000000 / 18699419) false)
              (Tree.witness (1) false)))
          (Tree.witness (-50000000 / 18699419) false))
        (Tree.split
          (Tree.witness (11 / 12) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) false)
              (Tree.witness (23 / 24) false))
            (Tree.witness (191 / 192) false))))
      (Tree.witness (-48 / 17) false)))

private theorem cover6LRLRRRR : Exterior false false true (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false false true (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 cover6LRLRRRRTree (by decide +kernel)


private theorem cover6LRLRRR : Exterior false false true (⟨(-1 / 2), (0), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(-1 / 2), (0), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover6LRLRRRL) (hr.symm ▸ cover6LRLRRRR)


private theorem cover6LRLRR : Exterior false false true (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(-1 / 2), (0), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover6LRLRRL) (hr.symm ▸ cover6LRLRRR)


private theorem cover6LRLR : Exterior false false true (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover6LRLRL) (hr.symm ▸ cover6LRLRR)


private theorem cover6LRL : Exterior false false true (⟨(-1), (0), (0), (1), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) 3 = (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) 3 = (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (-1), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(-1), (0), (0), (1), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) 3 (hl.symm ▸ cover6LRLL) (hr.symm ▸ cover6LRLR)

public theorem cover6LRL_checked : Exterior false false true (⟨(-1), (0), (0), (1), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) := cover6LRL

end CFM.Six.PhaseCover
