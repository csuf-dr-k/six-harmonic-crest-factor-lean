module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover2LLLLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-192 / 47) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 17) true)
          (Tree.witness (48 / 35) false))
        (Tree.split
          (Tree.witness (-96 / 23) true)
          (Tree.split
            (Tree.witness (-32 / 7) true)
            (Tree.split
              (Tree.witness (-192 / 43) true)
              (Tree.witness (6 / 5) false)))))
      (Tree.witness (-32 / 7) true)))

private theorem cover2LLLLLL : Exterior true false true (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 cover2LLLLLLTree (by decide +kernel)

private def cover2LLLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 55) true)
        (Tree.witness (-19 / 48) true))
      (Tree.split
        (Tree.witness (-65 / 192) true)
        (Tree.witness (-19 / 48) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-64 / 19) true)
        (Tree.split
          (Tree.witness (-96 / 25) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 29) true)
                  (Tree.witness (-49 / 96) true))
                (Tree.witness (-192 / 49) true))
              (Tree.witness (-192 / 47) true))
            (Tree.split
              (Tree.witness (-79 / 192) true)
              (Tree.witness (-48 / 11) true)))))
      (Tree.witness (-192 / 43) true)))

private theorem cover2LLLLLRL : Exterior true false true (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 cover2LLLLLRLTree (by decide +kernel)

private def cover2LLLLLRRLLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-32 / 9) true)
    (Tree.split
      (Tree.split
        (Tree.witness (64 / 45) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 53) true)
            (Tree.split
              (Tree.witness (-32 / 9) true)
              (Tree.witness (24 / 17) false)))
          (Tree.witness (64 / 45) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 133) false)
          (Tree.split
            (Tree.witness (-48 / 13) true)
            (Tree.split
              (Tree.witness (-192 / 53) true)
              (Tree.witness (192 / 131) false))))
        (Tree.witness (-192 / 47) true))))

private theorem cover2LLLLLRRLLLL : Exterior true false true (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 1 cover2LLLLLRRLLLLTree (by decide +kernel)

private def cover2LLLLLRRLLLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-13 / 32) true)
    (Tree.split
      (Tree.split
        (Tree.witness (-96 / 29) true)
        (Tree.witness (-23 / 48) true))
      (Tree.witness (-48 / 13) true)))

private theorem cover2LLLLLRRLLLRL : Exterior true false true (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 2 cover2LLLLLRRLLLRLTree (by decide +kernel)

private def cover2LLLLLRRLLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-77 / 192) true)
        (Tree.split
          (Tree.witness (3 / 2) false)
          (Tree.split
            (Tree.witness (16 / 11) false)
            (Tree.split
              (Tree.witness (-64 / 43) false)
              (Tree.witness (192 / 131) false)))))
      (Tree.split
        (Tree.witness (-85 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-85 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 45) false)
                (Tree.split
                  (Tree.witness (-7 / 16) true)
                  (Tree.split
                    (Tree.witness (-25 / 64) true)
                    (Tree.split
                      (Tree.witness (-83 / 192) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (16 / 11) false)
                          (Tree.witness (-71 / 96) true))
                        (Tree.witness (-85 / 192) true))))))
              (Tree.witness (-43 / 96) true)))
          (Tree.split
            (Tree.witness (-107 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-79 / 192) true)
                  (Tree.split
                    (Tree.witness (96 / 67) false)
                    (Tree.witness (-64 / 43) false)))
                (Tree.split
                  (Tree.witness (-43 / 96) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.split
                        (Tree.witness (-3 / 4) true)
                        (Tree.witness (-43 / 96) true)))
                    (Tree.witness (-60607241 / 100000000) true))))
              (Tree.witness (-89 / 192) true))))))
    (Tree.witness (-11 / 24) true))

private theorem cover2LLLLLRRLLLRRLL : Exterior true false true (⟨(-1 / 4), (0), (-1 / 4), (0), (-1), (-3 / 4), (-1), (-3 / 4), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 4), (0), (-1 / 4), (0), (-1), (-3 / 4), (-1), (-3 / 4), (-1), (-1 / 2)⟩ : Box) 4 cover2LLLLLRRLLLRRLLTree (by decide +kernel)

private def cover2LLLLLRRLLLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-73 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 133) false)
          (Tree.split
            (Tree.witness (-64 / 41) false)
            (Tree.witness (-73 / 192) true)))
        (Tree.witness (-64 / 41) false)))
    (Tree.split
      (Tree.witness (-77 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-77 / 192) true)
                (Tree.witness (64 / 45) false))
              (Tree.split
                (Tree.witness (-13 / 32) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (96 / 67) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-35 / 96) true)
                        (Tree.split
                          (Tree.witness (-19 / 48) true)
                          (Tree.witness (64 / 45) false)))
                      (Tree.witness (-77 / 192) true)))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (24 / 17) false)
                        (Tree.split
                          (Tree.witness (-77 / 192) true)
                          (Tree.witness (-37 / 48) true)))
                      (Tree.witness (-79 / 192) true))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-64 / 41) false)
                        (Tree.split
                          (Tree.witness (-37 / 96) true)
                          (Tree.witness (-145 / 192) true)))
                      (Tree.witness (-19 / 48) true))))))
            (Tree.witness (-5 / 12) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-25 / 64) true)
                (Tree.split
                  (Tree.witness (-71 / 192) true)
                  (Tree.witness (-48 / 31) false)))
              (Tree.split
                (Tree.witness (-19 / 48) true)
                (Tree.split
                  (Tree.witness (-23 / 64) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-48 / 31) false)
                        (Tree.split
                          (Tree.witness (-73 / 192) true)
                          (Tree.split
                            (Tree.split
                              (Tree.split
                                (Tree.witness (-19 / 24) true)
                                (Tree.witness (-3 / 8) true))
                              (Tree.witness (-192 / 121) false))
                            (Tree.witness (-25 / 32) true))))
                      (Tree.witness (-25 / 64) true))
                    (Tree.split
                      (Tree.witness (-192 / 121) false)
                      (Tree.witness (-37 / 96) true))))))
            (Tree.witness (-77 / 192) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-32 / 21) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-77 / 192) true)
                  (Tree.witness (-3 / 2) false))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-48 / 31) false)
                      (Tree.witness (-19 / 48) true))
                    (Tree.witness (-192 / 121) false))
                  (Tree.witness (-32 / 21) false))))
            (Tree.witness (-19 / 48) true))
          (Tree.split
            (Tree.witness (-64 / 41) false)
            (Tree.witness (-37 / 96) true))))))

private theorem cover2LLLLLRRLLLRRLRL : Exterior true false true (⟨(-1 / 4), (0), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 4), (0), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) 0 cover2LLLLLRRLLLRRLRLTree (by decide +kernel)

private def cover2LLLLLRRLLLRRLRRTree : Tree :=
  (Tree.witness (-79 / 192) true)

private theorem cover2LLLLLRRLLLRRLRR : Exterior true false true (⟨(-1 / 4), (0), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 4), (0), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2)⟩ : Box) 0 cover2LLLLLRRLLLRRLRRTree (by decide +kernel)


private theorem cover2LLLLLRRLLLRRLR : Exterior true false true (⟨(-1 / 4), (0), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 4 = (⟨(-1 / 4), (0), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 4 = (⟨(-1 / 4), (0), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 4), (0), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 4 (hl.symm ▸ cover2LLLLLRRLLLRRLRL) (hr.symm ▸ cover2LLLLLRRLLLRRLRR)


private theorem cover2LLLLLRRLLLRRL : Exterior true false true (⟨(-1 / 4), (0), (-1 / 4), (0), (-1), (-3 / 4), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1 / 4), (0), (-1), (-3 / 4), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 3 = (⟨(-1 / 4), (0), (-1 / 4), (0), (-1), (-3 / 4), (-1), (-3 / 4), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1 / 4), (0), (-1), (-3 / 4), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 3 = (⟨(-1 / 4), (0), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 4), (0), (-1 / 4), (0), (-1), (-3 / 4), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 3 (hl.symm ▸ cover2LLLLLRRLLLRRLL) (hr.symm ▸ cover2LLLLLRRLLLRRLR)

private def cover2LLLLLRRLLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 127) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-85 / 192) true)
            (Tree.witness (-192 / 131) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-3 / 2) false)
                (Tree.witness (-95 / 192) true)))
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.witness (-31 / 64) true))
    (Tree.split
      (Tree.witness (-48 / 31) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-13 / 32) true)
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 47) false)
              (Tree.split
                (Tree.witness (-192 / 125) false)
                (Tree.witness (-43 / 96) true)))
            (Tree.witness (-64 / 41) false)))
        (Tree.split
          (Tree.witness (-29 / 64) true)
          (Tree.split
            (Tree.witness (-27 / 64) true)
            (Tree.split
              (Tree.witness (-95 / 192) true)
              (Tree.witness (-96 / 59) false)))))))

private theorem cover2LLLLLRRLLLRRR : Exterior true false true (⟨(-1 / 4), (0), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 4), (0), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 3 cover2LLLLLRRLLLRRRTree (by decide +kernel)


private theorem cover2LLLLLRRLLLRR : Exterior true false true (⟨(-1 / 4), (0), (-1 / 4), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1 / 4), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 2 = (⟨(-1 / 4), (0), (-1 / 4), (0), (-1), (-3 / 4), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1 / 4), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 2 = (⟨(-1 / 4), (0), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 4), (0), (-1 / 4), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 2 (hl.symm ▸ cover2LLLLLRRLLLRRL) (hr.symm ▸ cover2LLLLLRRLLLRRR)


private theorem cover2LLLLLRRLLLR : Exterior true false true (⟨(-1 / 4), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(-1 / 4), (0), (-1 / 4), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 4), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 1 (hl.symm ▸ cover2LLLLLRRLLLRL) (hr.symm ▸ cover2LLLLLRRLLLRR)


private theorem cover2LLLLLRRLLL : Exterior true false true (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(-1 / 4), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 0 (hl.symm ▸ cover2LLLLLRRLLLL) (hr.symm ▸ cover2LLLLLRRLLLR)

private def cover2LLLLLRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-7 / 16) true)
      (Tree.witness (48 / 35) false))
    (Tree.witness (-23 / 48) true))

private theorem cover2LLLLLRRLLR : Exterior true false true (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 0 cover2LLLLLRRLLRTree (by decide +kernel)


private theorem cover2LLLLLRRLL : Exterior true false true (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover2LLLLLRRLLL) (hr.symm ▸ cover2LLLLLRRLLR)

private def cover2LLLLLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-96 / 23) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 49) true)
                (Tree.split
                  (Tree.witness (-23 / 64) true)
                  (Tree.witness (-96 / 59) false)))
              (Tree.split
                (Tree.witness (-192 / 47) true)
                (Tree.witness (-71 / 192) true)))
            (Tree.witness (-11 / 32) true))
          (Tree.split
            (Tree.witness (-4) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-4) true)
                (Tree.witness (-64 / 39) false))
              (Tree.witness (-32 / 7) true)))))
      (Tree.split
        (Tree.witness (-17 / 48) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-37 / 96) true)
                  (Tree.split
                    (Tree.witness (-17 / 48) true)
                    (Tree.witness (-8 / 5) false)))
                (Tree.split
                  (Tree.witness (-77 / 192) true)
                  (Tree.split
                    (Tree.witness (-35 / 96) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-96 / 61) false)
                        (Tree.witness (-25 / 64) true))
                      (Tree.witness (-35 / 96) true)))))
              (Tree.witness (-13 / 32) true))
            (Tree.witness (-73 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 121) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-77 / 192) true)
                  (Tree.witness (-48 / 29) false))
                (Tree.split
                  (Tree.witness (-27 / 64) true)
                  (Tree.split
                    (Tree.witness (-79 / 192) true)
                    (Tree.witness (-96 / 59) false)))))
            (Tree.split
              (Tree.split
                (Tree.witness (-32 / 19) false)
                (Tree.split
                  (Tree.witness (-73 / 192) true)
                  (Tree.witness (-64 / 37) false)))
              (Tree.witness (-37 / 96) true))))))
    (Tree.split
      (Tree.split
        (Tree.witness (-5 / 12) true)
        (Tree.split
          (Tree.witness (-13 / 32) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-32 / 7) true)
              (Tree.witness (-15 / 32) true))
            (Tree.witness (-37 / 96) true))))
      (Tree.witness (-83 / 192) true)))

private theorem cover2LLLLLRRLR : Exterior true false true (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 cover2LLLLLRRLRTree (by decide +kernel)


private theorem cover2LLLLLRRL : Exterior true false true (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover2LLLLLRRLL) (hr.symm ▸ cover2LLLLLRRLR)

private def cover2LLLLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-96 / 65) false)
        (Tree.split
          (Tree.witness (-48 / 13) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 133) false)
                (Tree.split
                  (Tree.witness (-192 / 127) false)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-192 / 125) false))
            (Tree.witness (-96 / 65) false))))
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 41) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-4) true)
                  (Tree.witness (-35 / 64) true))
                (Tree.witness (-55 / 96) true))
              (Tree.split
                (Tree.witness (-192 / 47) true)
                (Tree.split
                  (Tree.witness (-32 / 7) true)
                  (Tree.witness (-53 / 96) true))))
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 125) false)
                (Tree.witness (-13 / 24) true))
              (Tree.witness (-32 / 7) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (-43 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 47) true)
                (Tree.witness (-115 / 192) true))
              (Tree.witness (-192 / 43) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-19 / 32) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-4) true)
                    (Tree.split
                      (Tree.witness (-95 / 192) true)
                      (Tree.witness (-8 / 5) false)))
                  (Tree.witness (-53 / 96) true))
                (Tree.witness (-7 / 12) true)))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-192 / 121) false)
                (Tree.witness (-37 / 64) true)))))))
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 47) true)
        (Tree.split
          (Tree.witness (-4) true)
          (Tree.witness (-192 / 115) false)))
      (Tree.split
        (Tree.witness (-24 / 5) true)
        (Tree.split
          (Tree.witness (-24 / 5) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-48 / 11) true)
                  (Tree.split
                    (Tree.witness (-29 / 64) true)
                    (Tree.split
                      (Tree.witness (-89 / 192) true)
                      (Tree.witness (-64 / 39) false))))
                (Tree.witness (-101 / 192) true))
              (Tree.split
                (Tree.witness (-192 / 37) true)
                (Tree.witness (-95 / 192) true)))
            (Tree.witness (-16 / 3) true))))))

private theorem cover2LLLLLRRR : Exterior true false true (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 cover2LLLLLRRRTree (by decide +kernel)


private theorem cover2LLLLLRR : Exterior true false true (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover2LLLLLRRL) (hr.symm ▸ cover2LLLLLRRR)


private theorem cover2LLLLLR : Exterior true false true (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover2LLLLLRL) (hr.symm ▸ cover2LLLLLRR)


private theorem cover2LLLLL : Exterior true false true (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover2LLLLLL) (hr.symm ▸ cover2LLLLLR)

private def cover2LLLLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 151) false)
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 25) false)
            (Tree.split
              (Tree.witness (-23 / 48) true)
              (Tree.witness (16 / 13) false)))
          (Tree.witness (-89 / 192) true)))
      (Tree.witness (12 / 11) false))
    (Tree.witness (8 / 7) false))

private theorem cover2LLLLRLLL : Exterior true false true (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true false true (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 cover2LLLLRLLLTree (by decide +kernel)

private def cover2LLLLRLLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-96 / 25) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-32 / 9) true)
            (Tree.witness (-103 / 192) true))
          (Tree.witness (-64 / 15) true))
        (Tree.witness (-48 / 11) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-97 / 192) true)
          (Tree.witness (-24 / 5) true))
        (Tree.witness (-32 / 7) true))))

private theorem cover2LLLLRLLRLL : Exterior true false true (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 0 cover2LLLLRLLRLLTree (by decide +kernel)

private def cover2LLLLRLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-16 / 5) true)
              (Tree.witness (-107 / 192) true))
            (Tree.witness (-192 / 175) false))
          (Tree.witness (-192 / 53) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-4) true)
            (Tree.split
              (Tree.witness (-48 / 13) true)
              (Tree.witness (-19 / 32) true)))
          (Tree.witness (-96 / 25) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-7 / 12) true)
          (Tree.witness (1) false))
        (Tree.split
          (Tree.witness (-55 / 96) true)
          (Tree.witness (-96 / 23) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-37 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 43) false)
              (Tree.witness (-35 / 64) true))
            (Tree.split
              (Tree.witness (63 / 64) false)
              (Tree.witness (-37 / 64) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-19 / 32) true)
                  (Tree.witness (5 / 16) false))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-4) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-19 / 32) true)
                    (Tree.witness (-48 / 11) true))
                  (Tree.witness (29 / 96) false))
                (Tree.split
                  (Tree.witness (-7 / 12) true)
                  (Tree.witness (-32 / 7) true))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-96 / 25) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-64 / 15) true)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-96 / 23) true)))
                (Tree.split
                  (Tree.witness (-113 / 192) true)
                  (Tree.witness (-192 / 43) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-29 / 48) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.split
                      (Tree.witness (7 / 24) false)
                      (Tree.witness (-60607241 / 100000000) true))))
                (Tree.witness (-60607241 / 100000000) true))))))
      (Tree.split
        (Tree.witness (-109 / 192) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 15) true)
              (Tree.witness (-115 / 192) true))
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover2LLLLRLLRLR : Exterior true false true (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound true false true (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 0 cover2LLLLRLLRLRTree (by decide +kernel)


private theorem cover2LLLLRLLRL : Exterior true false true (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover2LLLLRLLRLL) (hr.symm ▸ cover2LLLLRLLRLR)

private def cover2LLLLRLLRRTree : Tree :=
  (Tree.split
    (Tree.witness (-32 / 7) true)
    (Tree.split
      (Tree.witness (-24 / 5) true)
      (Tree.split
        (Tree.split
          (Tree.witness (187 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 15) true)
              (Tree.split
                (Tree.witness (-96 / 23) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (31 / 32) false)
                    (Tree.witness (-24 / 5) true))
                  (Tree.split
                    (Tree.witness (31 / 32) false)
                    (Tree.witness (-32 / 7) true)))))
            (Tree.witness (-96 / 19) true)))
        (Tree.split
          (Tree.witness (31 / 32) false)
          (Tree.witness (-16 / 3) true)))))

private theorem cover2LLLLRLLRR : Exterior true false true (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1)⟩ : Box) :=
  check_sound true false true (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1)⟩ : Box) 4 cover2LLLLRLLRRTree (by decide +kernel)


private theorem cover2LLLLRLLR : Exterior true false true (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover2LLLLRLLRL) (hr.symm ▸ cover2LLLLRLLRR)


private theorem cover2LLLLRLL : Exterior true false true (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover2LLLLRLLL) (hr.symm ▸ cover2LLLLRLLR)

private def cover2LLLLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (32 / 27) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 37) false)
              (Tree.witness (-48 / 11) true))
            (Tree.witness (64 / 49) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-31 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 15) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-192 / 41) true)))
            (Tree.witness (16 / 13) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-37 / 64) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-32 / 7) true)
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 19) true)
          (Tree.split
            (Tree.witness (-64 / 13) true)
            (Tree.split
              (Tree.witness (16 / 13) false)
              (Tree.witness (-192 / 37) true))))
        (Tree.witness (192 / 181) false))))

private theorem cover2LLLLRLR : Exterior true false true (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true false true (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 cover2LLLLRLRTree (by decide +kernel)


private theorem cover2LLLLRL : Exterior true false true (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover2LLLLRLL) (hr.symm ▸ cover2LLLLRLR)

private def cover2LLLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-23 / 48) true)
      (Tree.split
        (Tree.split
          (Tree.witness (7 / 24) false)
          (Tree.witness (-9 / 16) true))
        (Tree.witness (-37 / 64) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-89 / 192) true)
              (Tree.witness (-11 / 24) true))
            (Tree.split
              (Tree.witness (-89 / 192) true)
              (Tree.witness (-11 / 24) true)))
          (Tree.witness (-15 / 32) true))
        (Tree.witness (-23 / 48) true))
      (Tree.split
        (Tree.witness (47 / 48) false)
        (Tree.split
          (Tree.split
            (Tree.witness (11 / 48) false)
            (Tree.witness (-49 / 96) true))
          (Tree.witness (-103 / 192) true)))))

private theorem cover2LLLLRRLL : Exterior true false true (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 cover2LLLLRRLLTree (by decide +kernel)

private def cover2LLLLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-101 / 192) true)
            (Tree.split
              (Tree.witness (-48 / 11) true)
              (Tree.witness (-103 / 192) true)))
          (Tree.split
            (Tree.witness (11 / 32) false)
            (Tree.split
              (Tree.witness (-192 / 47) true)
              (Tree.witness (21 / 64) false))))
        (Tree.split
          (Tree.witness (-33 / 64) true)
          (Tree.split
            (Tree.witness (-17 / 32) true)
            (Tree.split
              (Tree.witness (-96 / 23) true)
              (Tree.witness (-107 / 192) true)))))
      (Tree.split
        (Tree.witness (11 / 32) false)
        (Tree.witness (-13 / 24) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-37 / 64) true)
          (Tree.witness (7 / 24) false))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover2LLLLRRLRL : Exterior true false true (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 cover2LLLLRRLRLTree (by decide +kernel)

private def cover2LLLLRRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 47) true)
            (Tree.split
              (Tree.witness (-24 / 5) true)
              (Tree.witness (-97 / 192) true)))
          (Tree.split
            (Tree.witness (-192 / 43) true)
            (Tree.split
              (Tree.witness (-64 / 13) true)
              (Tree.split
                (Tree.witness (192 / 29) false)
                (Tree.witness (-97 / 192) true)))))
        (Tree.witness (-24 / 5) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-89 / 192) true)
          (Tree.witness (-11 / 24) true))
        (Tree.witness (-24 / 5) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-89 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-32 / 7) true)
            (Tree.witness (5 / 16) false))
          (Tree.witness (192 / 29) false)))
      (Tree.split
        (Tree.witness (-97 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 41) true)
            (Tree.witness (-107 / 192) true))
          (Tree.witness (-6) true)))))

private theorem cover2LLLLRRLRRL : Exterior true false true (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 0 cover2LLLLRRLRRLTree (by decide +kernel)

private def cover2LLLLRRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 59) false)
            (Tree.witness (-53 / 96) true))
          (Tree.split
            (Tree.witness (91 / 96) false)
            (Tree.witness (-55 / 96) true)))
        (Tree.witness (31 / 32) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (29 / 96) false)
                  (Tree.witness (-24 / 5) true))
                (Tree.witness (-24 / 5) true))
              (Tree.witness (-192 / 37) true))
            (Tree.split
              (Tree.witness (55 / 192) false)
              (Tree.split
                (Tree.witness (-37 / 64) true)
                (Tree.witness (9 / 32) false))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-115 / 192) true)
                  (Tree.witness (91 / 96) false))
                (Tree.split
                  (Tree.witness (13 / 48) false)
                  (Tree.split
                    (Tree.witness (-96 / 19) true)
                    (Tree.split
                      (Tree.witness (-96 / 19) true)
                      (Tree.witness (25 / 96) false)))))
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (91 / 96) false))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-96 / 17) true))))
            (Tree.witness (25 / 96) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 19) true)
            (Tree.witness (192 / 37) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (173 / 192) false)
                (Tree.witness (25000000 / 5300587) false))
              (Tree.split
                (Tree.witness (173 / 192) false)
                (Tree.witness (-16 / 3) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (91 / 96) false)
                (Tree.witness (25000000 / 5300587) false))
              (Tree.split
                (Tree.witness (91 / 96) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) false)
                    (Tree.split
                      (Tree.witness (-64 / 11) true)
                      (Tree.witness (-60607241 / 100000000) true)))
                  (Tree.witness (25000000 / 5300587) false))))))))
    (Tree.split
      (Tree.split
        (Tree.witness (-9 / 16) true)
        (Tree.witness (23 / 24) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 19) true)
            (Tree.witness (-19 / 32) true))
          (Tree.witness (-19 / 32) true))
        (Tree.split
          (Tree.witness (-192 / 35) true)
          (Tree.split
            (Tree.witness (-192 / 35) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-109 / 192) true)
                (Tree.witness (-48 / 7) true))
              (Tree.witness (-113 / 192) true)))))))

private theorem cover2LLLLRRLRRRL : Exterior true false true (⟨(-1 / 2), (-1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 2), (-1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 1 cover2LLLLRRLRRRLTree (by decide +kernel)

private def cover2LLLLRRLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-13 / 24) true)
      (Tree.split
        (Tree.witness (-109 / 192) true)
        (Tree.split
          (Tree.witness (25000000 / 5300587) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-19 / 32) true)
                  (Tree.witness (25000000 / 5300587) false))
                (Tree.witness (25000000 / 5300587) false))
              (Tree.split
                (Tree.witness (-7 / 12) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (25000000 / 5300587) false))))
            (Tree.witness (-109 / 192) true)))))
    (Tree.witness (-107 / 192) true))

private theorem cover2LLLLRRLRRRR : Exterior true false true (⟨(-1 / 4), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 4), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 1 cover2LLLLRRLRRRRTree (by decide +kernel)


private theorem cover2LLLLRRLRRR : Exterior true false true (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 0 = (⟨(-1 / 2), (-1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 0 = (⟨(-1 / 4), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 0 (hl.symm ▸ cover2LLLLRRLRRRL) (hr.symm ▸ cover2LLLLRRLRRRR)


private theorem cover2LLLLRRLRR : Exterior true false true (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1)⟩ : Box) 4 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1)⟩ : Box) 4 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover2LLLLRRLRRL) (hr.symm ▸ cover2LLLLRRLRRR)


private theorem cover2LLLLRRLR : Exterior true false true (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover2LLLLRRLRL) (hr.symm ▸ cover2LLLLRRLRR)


private theorem cover2LLLLRRL : Exterior true false true (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover2LLLLRRLL) (hr.symm ▸ cover2LLLLRRLR)

private def cover2LLLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-101 / 192) true)
      (Tree.split
        (Tree.witness (-47 / 96) true)
        (Tree.witness (-49 / 96) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-107 / 192) true)
              (Tree.split
                (Tree.witness (-115 / 192) true)
                (Tree.split
                  (Tree.witness (-192 / 41) true)
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-113 / 192) true))
          (Tree.witness (-115 / 192) true))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-31 / 64) true)
              (Tree.witness (-16 / 3) true))
            (Tree.split
              (Tree.witness (-49 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 37) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-6) true))))
          (Tree.witness (-31 / 64) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-9 / 16) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-6) true)
                  (Tree.witness (-55 / 96) true))))
            (Tree.witness (-19 / 32) true))
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover2LLLLRRR : Exterior true false true (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 cover2LLLLRRRTree (by decide +kernel)


private theorem cover2LLLLRR : Exterior true false true (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover2LLLLRRL) (hr.symm ▸ cover2LLLLRRR)


private theorem cover2LLLLR : Exterior true false true (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover2LLLLRL) (hr.symm ▸ cover2LLLLRR)


private theorem cover2LLLL : Exterior true false true (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover2LLLLL) (hr.symm ▸ cover2LLLLR)

private def cover2LLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-67 / 192) true)
      (Tree.split
        (Tree.witness (-192 / 43) true)
        (Tree.witness (-67 / 192) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1 / 3) true)
                (Tree.split
                  (Tree.witness (-4) true)
                  (Tree.witness (-17 / 48) true))))
            (Tree.witness (-31 / 96) true))
          (Tree.split
            (Tree.witness (-64 / 11) true)
            (Tree.witness (-25 / 64) true)))
        (Tree.witness (-19 / 48) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 23) true)
            (Tree.split
              (Tree.witness (-192 / 47) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 47) true)
                  (Tree.witness (-1 / 3) true))
                (Tree.witness (-192 / 43) true))))
          (Tree.witness (-192 / 37) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-65 / 192) true)
              (Tree.split
                (Tree.witness (-17 / 48) true)
                (Tree.split
                  (Tree.witness (-192 / 43) true)
                  (Tree.split
                    (Tree.witness (121 / 192) false)
                    (Tree.witness (-24 / 5) true)))))
            (Tree.split
              (Tree.witness (-71 / 192) true)
              (Tree.split
                (Tree.witness (-25 / 64) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (31 / 48) false)
                    (Tree.witness (-17 / 48) true))
                  (Tree.witness (-23 / 64) true)))))
          (Tree.split
            (Tree.witness (-64 / 11) true)
            (Tree.witness (-19 / 48) true))))))

private theorem cover2LLLRLL : Exterior true false true (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 cover2LLLRLLTree (by decide +kernel)

private def cover2LLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-37 / 96) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-31 / 96) true)
          (Tree.split
            (Tree.witness (-96 / 19) true)
            (Tree.witness (-73 / 192) true)))
        (Tree.witness (-37 / 96) true)))
    (Tree.split
      (Tree.witness (-35 / 96) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-192 / 43) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 43) true)
                      (Tree.witness (-192 / 115) false))
                    (Tree.witness (-64 / 13) true))
                  (Tree.witness (-3 / 8) true))
                (Tree.split
                  (Tree.witness (-96 / 59) false)
                  (Tree.split
                    (Tree.witness (-96 / 55) false)
                    (Tree.witness (-16 / 3) true)))))
            (Tree.split
              (Tree.split
                (Tree.witness (-37 / 96) true)
                (Tree.split
                  (Tree.witness (-64 / 35) false)
                  (Tree.witness (-73 / 192) true)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-31 / 96) true)
                      (Tree.split
                        (Tree.witness (-3 / 8) true)
                        (Tree.witness (-12 / 7) false)))
                    (Tree.witness (-3 / 8) true))
                  (Tree.witness (-77 / 192) true))
                (Tree.split
                  (Tree.witness (-192 / 115) false)
                  (Tree.split
                    (Tree.witness (-16 / 9) false)
                    (Tree.witness (-3 / 8) true))))))
          (Tree.split
            (Tree.split
              (Tree.witness (-16 / 3) true)
              (Tree.split
                (Tree.witness (-3 / 8) true)
                (Tree.witness (-192 / 35) true)))
            (Tree.split
              (Tree.witness (-25 / 64) true)
              (Tree.split
                (Tree.witness (-83 / 192) true)
                (Tree.split
                  (Tree.witness (-192 / 35) true)
                  (Tree.witness (-27 / 64) true))))))
        (Tree.witness (-35 / 96) true))))

private theorem cover2LLLRLR : Exterior true false true (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 cover2LLLRLRTree (by decide +kernel)


private theorem cover2LLLRL : Exterior true false true (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover2LLLRLL) (hr.symm ▸ cover2LLLRLR)

private def cover2LLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 25) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-79 / 192) true)
                (Tree.witness (-192 / 23) true))
              (Tree.witness (-11 / 24) true)))
          (Tree.witness (167 / 192) false))
        (Tree.split
          (Tree.witness (-15 / 32) true)
          (Tree.witness (173 / 192) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (-6) true)
          (Tree.split
            (Tree.witness (-192 / 25) true)
            (Tree.split
              (Tree.split
                (Tree.witness (55 / 64) false)
                (Tree.witness (25000000 / 5300587) false))
              (Tree.witness (-96 / 11) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 9) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-91 / 192) true)
                (Tree.witness (-48 / 7) true))
              (Tree.witness (-11 / 24) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 47) false)
              (Tree.witness (-32 / 3) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (51 / 64) false)
                  (Tree.witness (-1 / 2) true))
                (Tree.witness (-192 / 17) true))
              (Tree.split
                (Tree.witness (-15 / 32) true)
                (Tree.witness (-64 / 7) true)))))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (95 / 96) false)
            (Tree.witness (-15 / 32) true))
          (Tree.witness (83 / 96) false))
        (Tree.witness (-23 / 48) true))
      (Tree.witness (-12) true)))

private theorem cover2LLLRRL : Exterior true false true (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true false true (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 cover2LLLRRLTree (by decide +kernel)

private def cover2LLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-89 / 192) true)
          (Tree.split
            (Tree.witness (57 / 64) false)
            (Tree.witness (-89 / 192) true)))
        (Tree.witness (-95 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 29) true)
                  (Tree.witness (-91 / 192) true))
                (Tree.witness (-192 / 31) true))
              (Tree.witness (-96 / 13) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-31 / 64) true)
                (Tree.witness (25000000 / 5300587) false))
              (Tree.witness (-89 / 192) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (43 / 48) false)
                (Tree.witness (25000000 / 5300587) false))
              (Tree.split
                (Tree.witness (43 / 48) false)
                (Tree.witness (-96 / 11) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) false)
                    (Tree.split
                      (Tree.witness (167 / 192) false)
                      (Tree.witness (-109 / 192) true)))
                  (Tree.witness (-13 / 24) true))
                (Tree.witness (25000000 / 5300587) false))
              (Tree.split
                (Tree.witness (-53 / 96) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) false)
                    (Tree.witness (-9 / 16) true))
                  (Tree.witness (25000000 / 5300587) false))))))
        (Tree.split
          (Tree.witness (-15 / 32) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-97 / 192) true)
                (Tree.witness (48 / 11) false))
              (Tree.split
                (Tree.witness (-35 / 64) true)
                (Tree.witness (-64 / 3) true)))
            (Tree.witness (-17 / 32) true)))))
    (Tree.split
      (Tree.witness (-95 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 23) true)
            (Tree.witness (-1 / 2) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-35 / 64) true)
                (Tree.witness (-8) true))
              (Tree.witness (-53 / 96) true))
            (Tree.witness (-55 / 96) true)))
        (Tree.witness (-97 / 192) true))))

private theorem cover2LLLRRR : Exterior true false true (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 cover2LLLRRRTree (by decide +kernel)


private theorem cover2LLLRR : Exterior true false true (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover2LLLRRL) (hr.symm ▸ cover2LLLRRR)


private theorem cover2LLLR : Exterior true false true (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover2LLLRL) (hr.symm ▸ cover2LLLRR)


private theorem cover2LLL : Exterior true false true (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) 3 = (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) 3 = (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) 3 (hl.symm ▸ cover2LLLL) (hr.symm ▸ cover2LLLR)

public theorem cover2LLL_checked : Exterior true false true (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) := cover2LLL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRRTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRR_checked : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRR
private def cover5LLRRRRRRRLRLLLRLLLLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (-29 / 48) true))))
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
                        (Tree.witness (-61 / 192) true))
                      (Tree.witness (-192 / 71) true))
                    (Tree.witness (-50000000 / 18699419) true))))))
          (Tree.witness (-50000000 / 18699419) true)))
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
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.witness (-31 / 96) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRRL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (9 / 16), (5 / 8), (1 / 2), (9 / 16), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (9 / 16), (5 / 8), (1 / 2), (9 / 16), (1 / 4), (3 / 8)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 18699419) true)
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
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.split
                          (Tree.witness (-192 / 71) true)
                          (Tree.witness (-60607241 / 100000000) true))))
                    (Tree.witness (-50000000 / 18699419) true)))
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (-60607241 / 100000000) true))))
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
                          (Tree.witness (-192 / 71) true)
                          (Tree.witness (-60607241 / 100000000) true)))
                      (Tree.witness (-96 / 35) true))
                    (Tree.witness (-50000000 / 18699419) true)))
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (-60607241 / 100000000) true)))))
          (Tree.witness (-50000000 / 18699419) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.witness (-19 / 64) true)
          (Tree.witness (-50000000 / 18699419) true)))
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.witness (-55 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 71) true)
              (Tree.witness (-67 / 192) true))
            (Tree.witness (-96 / 35) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (9 / 16), (5 / 8), (9 / 16), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (9 / 16), (5 / 8), (9 / 16), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (9 / 16), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (9 / 16), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 3 = (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (9 / 16), (5 / 8), (1 / 2), (9 / 16), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (9 / 16), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 3 = (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (9 / 16), (5 / 8), (9 / 16), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (9 / 16), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRRR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRR_checked : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (9 / 16), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRR
private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (25000000 / 5300587) true))
      (Tree.witness (15679283 / 100000000) false))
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
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (192 / 41) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (25000000 / 5300587) true)
                          (Tree.witness (15679283 / 100000000) false))
                        (Tree.witness (-60607241 / 100000000) true))
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (15679283 / 100000000) false)))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRRTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRR_checked : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRR
private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRRTree : Tree :=
  (Tree.witness (-13 / 48) true)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRRTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRR_checked : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRR
private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.witness (-59 / 96) true)))))
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-50000000 / 38852541) false)))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-9 / 32) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-55 / 192) true)
                  (Tree.split
                    (Tree.witness (-9 / 32) true)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.split
                  (Tree.witness (-9 / 32) true)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-9 / 32) true)
                  (Tree.split
                    (Tree.witness (-53 / 192) true)
                    (Tree.witness (-64 / 49) false)))
                (Tree.split
                  (Tree.witness (-9 / 32) true)
                  (Tree.split
                    (Tree.witness (-53 / 192) true)
                    (Tree.witness (-60607241 / 100000000) true))))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-7 / 24) true))
            (Tree.split
              (Tree.witness (-64 / 49) false)
              (Tree.witness (-55 / 192) true)))))
      (Tree.split
        (Tree.witness (-53 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-7 / 24) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-9 / 32) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-55 / 192) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-55 / 192) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (35 / 64), (9 / 16), (19 / 32), (39 / 64), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (35 / 64), (9 / 16), (19 / 32), (39 / 64), (9 / 32), (5 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-64 / 49) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-48 / 37) false))
        (Tree.witness (-50000000 / 38852541) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-59 / 96) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-119 / 192) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-1638027 / 6250000) true)))
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-119 / 192) true))))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLRRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (35 / 64), (9 / 16), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (35 / 64), (9 / 16), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-9 / 32) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.witness (-48 / 37) false)))
              (Tree.split
                (Tree.witness (-9 / 32) true)
                (Tree.split
                  (Tree.witness (-53 / 192) true)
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
                  (Tree.witness (-53 / 192) true)
                  (Tree.witness (-48 / 37) false)))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.witness (-64 / 49) false))))
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.witness (-55 / 192) true))
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.witness (-1638027 / 6250000) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-53 / 192) true)
          (Tree.witness (-13 / 48) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-53 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-1638027 / 6250000) true)))
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-119 / 192) true))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-53 / 192) true)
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
                (Tree.witness (-13 / 48) true)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (-9 / 32) true))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (-9 / 32) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLRRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (35 / 64), (9 / 16), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (35 / 64), (9 / 16), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (35 / 64), (9 / 16), (39 / 64), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (35 / 64), (9 / 16), (39 / 64), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (35 / 64), (9 / 16), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (35 / 64), (9 / 16), (39 / 64), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (35 / 64), (9 / 16), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (35 / 64), (9 / 16), (39 / 64), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (35 / 64), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (35 / 64), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (35 / 64), (9 / 16), (19 / 32), (39 / 64), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (35 / 64), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (35 / 64), (9 / 16), (39 / 64), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (35 / 64), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLRR)

public theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLR_checked : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (35 / 64), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLR
private def cover5LLRRRRRRRLRLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-47 / 192) true)
              (Tree.witness (-96 / 73) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-50000000 / 18699419) true))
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
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-96 / 35) true)))))
                (Tree.witness (9 / 64) false)))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-49 / 192) true)
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.witness (-192 / 67) true))

private theorem cover5LLRRRRRRRLRLLRRLL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) 2 cover5LLRRRRRRRLRLLRRLLTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLRRLL_checked : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) := cover5LLRRRRRRRLRLLRRLL
private def cover5LLRRRRRRRLRLLRRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-4 / 3) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-23 / 96) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-4 / 3) false)
                        (Tree.witness (-49 / 192) true))
                      (Tree.witness (-48 / 35) false))))
                (Tree.witness (25 / 192) false)))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-96 / 71) false)))
      (Tree.witness (1 / 8) false))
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
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-4 / 3) false)))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-64 / 47) false))))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (25 / 192) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-48 / 35) false)
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.split
                            (Tree.witness (-1638027 / 6250000) true)
                            (Tree.split
                              (Tree.witness (-1638027 / 6250000) true)
                              (Tree.split
                                (Tree.split
                                  (Tree.witness (-96 / 71) false)
                                  (Tree.witness (-1638027 / 6250000) true))
                                (Tree.witness (-1638027 / 6250000) true))))))
                      (Tree.split
                        (Tree.witness (1 / 8) false)
                        (Tree.witness (-1638027 / 6250000) true)))))
                (Tree.witness (25 / 192) false))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (1 / 8) false)
              (Tree.witness (-1638027 / 6250000) true)))))))

private theorem cover5LLRRRRRRRLRLLRRLRLR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (7 / 8), (1), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (7 / 8), (1), (1 / 4), (1 / 2)⟩ : Box) 4 cover5LLRRRRRRRLRLLRRLRLRTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLRRLRLR_checked : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (7 / 8), (1), (1 / 4), (1 / 2)⟩ : Box) := cover5LLRRRRRRRLRLLRRLRLR
private def cover5LLRRRRRRRRRRLRLRLRRLLLLLLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-5 / 16) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-59 / 192) true)
          (Tree.split
            (Tree.witness (-61 / 192) true)
            (Tree.split
              (Tree.witness (-59 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-29 / 96) true)
                    (Tree.witness (-43 / 64) true))
                  (Tree.witness (-31 / 96) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-29 / 96) true)
                    (Tree.split
                      (Tree.witness (-5 / 16) true)
                      (Tree.witness (-11 / 16) true)))
                  (Tree.witness (-31 / 96) true))))))
        (Tree.witness (-1 / 3) true))
      (Tree.witness (-29 / 96) true)))

private theorem cover5LLRRRRRRRRRRLRLRLRRLLLLLLLL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) 2 cover5LLRRRRRRRRRRLRLRLRRLLLLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRRRRLRLRLRRLLLLLLLRTree : Tree :=
  (Tree.split
    (Tree.witness (192 / 47) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 47) true)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 47) true)
              (Tree.split
                (Tree.witness (4) true)
                (Tree.split
                  (Tree.witness (-11 / 16) true)
                  (Tree.witness (4) true))))
            (Tree.witness (96 / 23) true)))
        (Tree.witness (192 / 47) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (4) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (4) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-19 / 64) true)
                        (Tree.split
                          (Tree.witness (4) true)
                          (Tree.split
                            (Tree.witness (-133 / 192) true)
                            (Tree.witness (-59 / 192) true))))
                      (Tree.witness (192 / 47) true)))
                  (Tree.witness (-29 / 96) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-19 / 64) true)
                      (Tree.witness (192 / 47) true))
                    (Tree.split
                      (Tree.witness (-7 / 24) true)
                      (Tree.witness (4) true)))
                  (Tree.witness (-59 / 192) true))))
            (Tree.witness (192 / 47) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 47) true)
                    (Tree.split
                      (Tree.witness (-7 / 24) true)
                      (Tree.witness (-133 / 192) true)))
                  (Tree.witness (-59 / 192) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-29 / 96) true)
                      (Tree.witness (192 / 47) true))
                    (Tree.split
                      (Tree.witness (-19 / 64) true)
                      (Tree.witness (-11 / 16) true)))
                  (Tree.witness (-59 / 192) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-131 / 192) true)
                  (Tree.split
                    (Tree.witness (-19 / 64) true)
                    (Tree.split
                      (Tree.witness (-5 / 16) true)
                      (Tree.witness (-131 / 192) true))))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-19 / 64) true)
                        (Tree.witness (-133 / 192) true))
                      (Tree.witness (-67 / 96) true))
                    (Tree.witness (-67 / 96) true))
                  (Tree.witness (-19 / 64) true))))
            (Tree.witness (4) true)))
        (Tree.split
          (Tree.witness (4) true)
          (Tree.split
            (Tree.witness (-61 / 192) true)
            (Tree.witness (192 / 47) true))))))

private theorem cover5LLRRRRRRRRRRLRLRLRRLLLLLLLR : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) 2 cover5LLRRRRRRRRRRLRLRLRRLLLLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRRRRLRLRLRRLLLLLLL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) 1 = (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) 1 = (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRRRRLRLRLRRLLLLLLLL) (hr.symm ▸ cover5LLRRRRRRRRRRLRLRLRRLLLLLLLR)

private def cover5LLRRRRRRRRRRLRLRLRRLLLLLLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-19 / 64) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-61 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-29 / 96) true)
                    (Tree.witness (-11 / 16) true))
                  (Tree.witness (-31 / 96) true))
                (Tree.witness (-29 / 96) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-133 / 192) true)
                  (Tree.witness (-61 / 192) true))
                (Tree.split
                  (Tree.witness (-133 / 192) true)
                  (Tree.witness (-61 / 192) true)))))
          (Tree.split
            (Tree.witness (-5 / 16) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-67 / 96) true)
                  (Tree.witness (-61 / 192) true))
                (Tree.witness (11 / 96) false))
              (Tree.witness (-133 / 192) true))))
        (Tree.witness (-21 / 64) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-61 / 192) true)
            (Tree.split
              (Tree.witness (-29 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-11 / 16) true)
                  (Tree.witness (-61 / 192) true))
                (Tree.split
                  (Tree.witness (-65 / 96) true)
                  (Tree.witness (-61 / 192) true)))))
          (Tree.witness (7 / 64) false))
        (Tree.witness (-21 / 64) true))))

private theorem cover5LLRRRRRRRRRRLRLRLRRLLLLLLRL : Exterior false true false (⟨(-3 / 32), (-1 / 16), (-1 / 4), (-7 / 32), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 32), (-1 / 16), (-1 / 4), (-7 / 32), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) 2 cover5LLRRRRRRRRRRLRLRLRRLLLLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRRRRLRLRLRRLLLLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 47) true)
          (Tree.split
            (Tree.split
              (Tree.witness (23 / 192) false)
              (Tree.split
                (Tree.witness (192 / 47) true)
                (Tree.witness (7 / 64) false)))
            (Tree.witness (96 / 23) true)))
        (Tree.witness (192 / 47) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (23 / 192) false)
              (Tree.split
                (Tree.witness (4) true)
                (Tree.witness (11 / 96) false)))
            (Tree.witness (96 / 23) true))
          (Tree.witness (7 / 64) false))
        (Tree.witness (192 / 49) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 47) true)
                (Tree.split
                  (Tree.witness (-67 / 96) true)
                  (Tree.witness (192 / 47) true)))
              (Tree.witness (-11 / 16) true))
            (Tree.witness (-67 / 96) true))
          (Tree.witness (-67 / 96) true))
        (Tree.split
          (Tree.witness (4) true)
          (Tree.split
            (Tree.witness (-59 / 192) true)
            (Tree.witness (192 / 47) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-133 / 192) true)
                  (Tree.split
                    (Tree.witness (-29 / 96) true)
                    (Tree.split
                      (Tree.witness (-5 / 16) true)
                      (Tree.witness (-67 / 96) true))))
                (Tree.split
                  (Tree.witness (-133 / 192) true)
                  (Tree.witness (-29 / 96) true)))
              (Tree.split
                (Tree.witness (-11 / 16) true)
                (Tree.split
                  (Tree.witness (-17 / 24) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-59 / 192) true)
                      (Tree.witness (-67 / 96) true))
                    (Tree.witness (-67 / 96) true)))))
            (Tree.witness (-11 / 16) true))
          (Tree.witness (-133 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-61 / 192) true)
            (Tree.witness (192 / 47) true))
          (Tree.split
            (Tree.witness (-59 / 192) true)
            (Tree.witness (192 / 49) true))))))

private theorem cover5LLRRRRRRRRRRLRLRLRRLLLLLLRR : Exterior false true false (⟨(-3 / 32), (-1 / 16), (-7 / 32), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 32), (-1 / 16), (-7 / 32), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) 2 cover5LLRRRRRRRRRRLRLRLRRLLLLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRRRRLRLRLRRLLLLLLR : Exterior false true false (⟨(-3 / 32), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 32), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) 1 = (⟨(-3 / 32), (-1 / 16), (-1 / 4), (-7 / 32), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 32), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) 1 = (⟨(-3 / 32), (-1 / 16), (-7 / 32), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 32), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRRRRLRLRLRRLLLLLLRL) (hr.symm ▸ cover5LLRRRRRRRRRRLRLRLRRLLLLLLRR)


private theorem cover5LLRRRRRRRRRRLRLRLRRLLLLLL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) 0 = (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) 0 = (⟨(-3 / 32), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRRRRLRLRLRRLLLLLLL) (hr.symm ▸ cover5LLRRRRRRRRRRLRLRLRRLLLLLLR)

private def cover5LLRRRRRRRRRRLRLRLRRLLLLLRTree : Tree :=
  (Tree.witness (-21 / 64) true)

private theorem cover5LLRRRRRRRRRRLRLRLRRLLLLLR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (9 / 16), (5 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (9 / 16), (5 / 8)⟩ : Box) 0 cover5LLRRRRRRRRRRLRLRLRRLLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRRRRLRLRLRRLLLLL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (1 / 2), (5 / 8)⟩ : Box) 4 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (1 / 2), (5 / 8)⟩ : Box) 4 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (9 / 16), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (1 / 2), (5 / 8)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRRRRLRLRLRRLLLLLL) (hr.symm ▸ cover5LLRRRRRRRRRRLRLRLRRLLLLLR)

private def cover5LLRRRRRRRRRRLRLRLRRLLLLRLLLTree : Tree :=
  (Tree.witness (-29 / 96) true)

private theorem cover5LLRRRRRRRRRRLRLRLRRLLLLRLLL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (5 / 8), (11 / 16), (15 / 16), (1), (1 / 2), (9 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (5 / 8), (11 / 16), (15 / 16), (1), (1 / 2), (9 / 16)⟩ : Box) 2 cover5LLRRRRRRRRRRLRLRLRRLLLLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRRRRLRLRLRRLLLLRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-29 / 96) true)
          (Tree.witness (96 / 23) true))
        (Tree.split
          (Tree.witness (-19 / 64) true)
          (Tree.witness (192 / 47) true)))
      (Tree.witness (-5 / 16) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (4) true))
        (Tree.witness (7 / 64) false))
      (Tree.witness (-5 / 16) true)))

private theorem cover5LLRRRRRRRRRRLRLRLRRLLLLRLLRL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (5 / 8), (21 / 32), (15 / 16), (1), (1 / 2), (9 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (5 / 8), (21 / 32), (15 / 16), (1), (1 / 2), (9 / 16)⟩ : Box) 3 cover5LLRRRRRRRRRRLRLRLRRLLLLRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRRRRLRLRLRRLLLLRLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-7 / 24) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-29 / 96) true)
                (Tree.split
                  (Tree.witness (-7 / 24) true)
                  (Tree.split
                    (Tree.witness (4) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-192 / 137) false)
                        (Tree.witness (-133 / 192) true))
                      (Tree.witness (-29 / 96) true)))))
              (Tree.split
                (Tree.witness (-19 / 64) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (4) true)
                    (Tree.split
                      (Tree.witness (-133 / 192) true)
                      (Tree.witness (-29 / 96) true)))
                  (Tree.witness (-131 / 192) true))))
            (Tree.witness (-59 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-55 / 192) true)
              (Tree.split
                (Tree.witness (-29 / 96) true)
                (Tree.split
                  (Tree.witness (-7 / 24) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-45 / 64) true)
                      (Tree.witness (-19 / 64) true))
                    (Tree.split
                      (Tree.witness (-67 / 96) true)
                      (Tree.witness (-29 / 96) true))))))
            (Tree.witness (-59 / 192) true))))
      (Tree.split
        (Tree.witness (192 / 47) true)
        (Tree.split
          (Tree.witness (4) true)
          (Tree.split
            (Tree.split
              (Tree.witness (4) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (4) true)
                  (Tree.witness (-67 / 96) true))
                (Tree.witness (-45 / 64) true)))
            (Tree.witness (4) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-29 / 96) true)
                (Tree.witness (4) true))
              (Tree.witness (7 / 64) false))
            (Tree.witness (-59 / 192) true))
          (Tree.witness (-55 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-7 / 24) true)
                (Tree.witness (-133 / 192) true))
              (Tree.witness (-133 / 192) true))
            (Tree.witness (-29 / 96) true))
          (Tree.split
            (Tree.witness (23 / 192) false)
            (Tree.witness (-29 / 96) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 47) true)
          (Tree.split
            (Tree.witness (11 / 96) false)
            (Tree.witness (192 / 47) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-17 / 24) true)
            (Tree.witness (4) true))
          (Tree.split
            (Tree.witness (-45 / 64) true)
            (Tree.split
              (Tree.witness (192 / 49) true)
              (Tree.witness (-11 / 16) true)))))))

private theorem cover5LLRRRRRRRRRRLRLRLRRLLLLRLLRRLL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (21 / 32), (11 / 16), (15 / 16), (31 / 32), (1 / 2), (17 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (21 / 32), (11 / 16), (15 / 16), (31 / 32), (1 / 2), (17 / 32)⟩ : Box) 0 cover5LLRRRRRRRRRRLRLRLRRLLLLRLLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRRRRLRLRLRRLLLLRLLRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-29 / 96) true)
    (Tree.split
      (Tree.witness (-61 / 192) true)
      (Tree.witness (4) true)))

private theorem cover5LLRRRRRRRRRRLRLRLRRLLLLRLLRRLR : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (21 / 32), (11 / 16), (15 / 16), (31 / 32), (17 / 32), (9 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (21 / 32), (11 / 16), (15 / 16), (31 / 32), (17 / 32), (9 / 16)⟩ : Box) 0 cover5LLRRRRRRRRRRLRLRLRRLLLLRLLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRRRRLRLRLRRLLLLRLLRRL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (21 / 32), (11 / 16), (15 / 16), (31 / 32), (1 / 2), (9 / 16)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (21 / 32), (11 / 16), (15 / 16), (31 / 32), (1 / 2), (9 / 16)⟩ : Box) 4 = (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (21 / 32), (11 / 16), (15 / 16), (31 / 32), (1 / 2), (17 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (21 / 32), (11 / 16), (15 / 16), (31 / 32), (1 / 2), (9 / 16)⟩ : Box) 4 = (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (21 / 32), (11 / 16), (15 / 16), (31 / 32), (17 / 32), (9 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (21 / 32), (11 / 16), (15 / 16), (31 / 32), (1 / 2), (9 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRRRRLRLRLRRLLLLRLLRRLL) (hr.symm ▸ cover5LLRRRRRRRRRRLRLRLRRLLLLRLLRRLR)

private def cover5LLRRRRRRRRRRLRLRLRRLLLLRLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-7 / 24) true)
        (Tree.split
          (Tree.split
            (Tree.witness (4) true)
            (Tree.split
              (Tree.witness (23 / 192) false)
              (Tree.witness (-19 / 64) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (4) true)
                      (Tree.witness (-55 / 192) true))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-67 / 96) true)
                        (Tree.witness (-7 / 24) true))
                      (Tree.split
                        (Tree.witness (-133 / 192) true)
                        (Tree.witness (-7 / 24) true))))
                  (Tree.witness (4) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (23 / 192) false)
                    (Tree.witness (-67 / 96) true))
                  (Tree.witness (-45 / 64) true)))
              (Tree.split
                (Tree.witness (4) true)
                (Tree.split
                  (Tree.witness (-19 / 64) true)
                  (Tree.witness (192 / 47) true))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-55 / 192) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-11 / 16) true)
                        (Tree.witness (-19 / 64) true))
                      (Tree.witness (-9 / 32) true)))
                  (Tree.split
                    (Tree.witness (4) true)
                    (Tree.split
                      (Tree.witness (4) true)
                      (Tree.split
                        (Tree.witness (-17 / 24) true)
                        (Tree.witness (4) true)))))
                (Tree.witness (11 / 96) false))
              (Tree.split
                (Tree.witness (-7 / 24) true)
                (Tree.split
                  (Tree.witness (-29 / 96) true)
                  (Tree.witness (4) true)))))))
      (Tree.split
        (Tree.split
          (Tree.witness (-7 / 24) true)
          (Tree.split
            (Tree.split
              (Tree.witness (7 / 64) false)
              (Tree.witness (-59 / 192) true))
            (Tree.witness (7 / 64) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (7 / 64) false)
              (Tree.witness (192 / 49) true))
            (Tree.witness (7 / 64) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-45 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-19 / 64) true)
                  (Tree.witness (4) true))
                (Tree.witness (11 / 96) false)))
            (Tree.witness (11 / 96) false)))))
    (Tree.witness (-29 / 96) true))

private theorem cover5LLRRRRRRRRRRLRLRLRRLLLLRLLRRR : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (21 / 32), (11 / 16), (31 / 32), (1), (1 / 2), (9 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (21 / 32), (11 / 16), (31 / 32), (1), (1 / 2), (9 / 16)⟩ : Box) 4 cover5LLRRRRRRRRRRLRLRLRRLLLLRLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRRRRLRLRLRRLLLLRLLRR : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (21 / 32), (11 / 16), (15 / 16), (1), (1 / 2), (9 / 16)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (21 / 32), (11 / 16), (15 / 16), (1), (1 / 2), (9 / 16)⟩ : Box) 3 = (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (21 / 32), (11 / 16), (15 / 16), (31 / 32), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (21 / 32), (11 / 16), (15 / 16), (1), (1 / 2), (9 / 16)⟩ : Box) 3 = (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (21 / 32), (11 / 16), (31 / 32), (1), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (21 / 32), (11 / 16), (15 / 16), (1), (1 / 2), (9 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRRRRLRLRLRRLLLLRLLRRL) (hr.symm ▸ cover5LLRRRRRRRRRRLRLRLRRLLLLRLLRRR)


private theorem cover5LLRRRRRRRRRRLRLRLRRLLLLRLLR : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (5 / 8), (11 / 16), (15 / 16), (1), (1 / 2), (9 / 16)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (5 / 8), (11 / 16), (15 / 16), (1), (1 / 2), (9 / 16)⟩ : Box) 2 = (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (5 / 8), (21 / 32), (15 / 16), (1), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (5 / 8), (11 / 16), (15 / 16), (1), (1 / 2), (9 / 16)⟩ : Box) 2 = (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (21 / 32), (11 / 16), (15 / 16), (1), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (5 / 8), (11 / 16), (15 / 16), (1), (1 / 2), (9 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRRRRLRLRLRRLLLLRLLRL) (hr.symm ▸ cover5LLRRRRRRRRRRLRLRLRRLLLLRLLRR)


private theorem cover5LLRRRRRRRRRRLRLRLRRLLLLRLL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (15 / 16), (1), (1 / 2), (9 / 16)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (15 / 16), (1), (1 / 2), (9 / 16)⟩ : Box) 1 = (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (5 / 8), (11 / 16), (15 / 16), (1), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (15 / 16), (1), (1 / 2), (9 / 16)⟩ : Box) 1 = (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (5 / 8), (11 / 16), (15 / 16), (1), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (15 / 16), (1), (1 / 2), (9 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRRRRLRLRLRRLLLLRLLL) (hr.symm ▸ cover5LLRRRRRRRRRRLRLRLRRLLLLRLLR)

private def cover5LLRRRRRRRRRRLRLRLRRLLLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-59 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.witness (7 / 64) false)
          (Tree.witness (-31 / 96) true))
        (Tree.witness (-7 / 24) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (7 / 64) false)
          (Tree.split
            (Tree.witness (-59 / 192) true)
            (Tree.witness (7 / 64) false)))
        (Tree.witness (7 / 64) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (7 / 64) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-17 / 24) true)
                    (Tree.split
                      (Tree.witness (-7 / 24) true)
                      (Tree.witness (-67 / 96) true)))
                  (Tree.witness (7 / 64) false)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-137 / 192) true)
                    (Tree.witness (4) true))
                  (Tree.witness (5 / 48) false))
                (Tree.witness (-17 / 24) true)))
            (Tree.witness (5 / 48) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-61 / 192) true)
              (Tree.split
                (Tree.witness (4) true)
                (Tree.split
                  (Tree.witness (4) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 49) true)
                      (Tree.witness (-133 / 192) true))
                    (Tree.witness (-5 / 16) true)))))
            (Tree.split
              (Tree.witness (-5 / 16) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (4) true)
                  (Tree.witness (5 / 48) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-137 / 192) true)
                    (Tree.witness (-59 / 192) true))
                  (Tree.split
                    (Tree.witness (-17 / 24) true)
                    (Tree.witness (-59 / 192) true)))))))
        (Tree.split
          (Tree.witness (5 / 48) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-61 / 192) true)
              (Tree.split
                (Tree.witness (-29 / 96) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (11 / 96) false)
                    (Tree.witness (-5 / 16) true))
                  (Tree.witness (-19 / 64) true))))
            (Tree.witness (5 / 48) false))))))

private theorem cover5LLRRRRRRRRRRLRLRLRRLLLLRLR : Exterior false true false (⟨(-3 / 32), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (15 / 16), (1), (1 / 2), (9 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 32), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (15 / 16), (1), (1 / 2), (9 / 16)⟩ : Box) 1 cover5LLRRRRRRRRRRLRLRLRRLLLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRRRRLRLRLRRLLLLRL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (15 / 16), (1), (1 / 2), (9 / 16)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (15 / 16), (1), (1 / 2), (9 / 16)⟩ : Box) 0 = (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (15 / 16), (1), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (15 / 16), (1), (1 / 2), (9 / 16)⟩ : Box) 0 = (⟨(-3 / 32), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (15 / 16), (1), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (15 / 16), (1), (1 / 2), (9 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRRRRLRLRLRRLLLLRLL) (hr.symm ▸ cover5LLRRRRRRRRRRLRLRLRRLLLLRLR)

private def cover5LLRRRRRRRRRRLRLRLRRLLLLRRTree : Tree :=
  (Tree.witness (-31 / 96) true)

private theorem cover5LLRRRRRRRRRRLRLRLRRLLLLRR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (15 / 16), (1), (9 / 16), (5 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (15 / 16), (1), (9 / 16), (5 / 8)⟩ : Box) 0 cover5LLRRRRRRRRRRLRLRLRRLLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRRRRLRLRLRRLLLLR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (15 / 16), (1), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (15 / 16), (1), (1 / 2), (5 / 8)⟩ : Box) 4 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (15 / 16), (1), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (15 / 16), (1), (1 / 2), (5 / 8)⟩ : Box) 4 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (15 / 16), (1), (9 / 16), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (15 / 16), (1), (1 / 2), (5 / 8)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRRRRLRLRLRRLLLLRL) (hr.symm ▸ cover5LLRRRRRRRRRRLRLRLRRLLLLRR)


private theorem cover5LLRRRRRRRRRRLRLRLRRLLLL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 3 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 3 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (15 / 16), (1), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRRRRLRLRLRRLLLLL) (hr.symm ▸ cover5LLRRRRRRRRRRLRLRLRRLLLLR)

public theorem cover5LLRRRRRRRRRRLRLRLRRLLLL_checked : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) := cover5LLRRRRRRRRRRLRLRLRRLLLL

end CFM.Six.PhaseCover
