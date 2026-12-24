module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover5LLRRLLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-1) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 47) false)
            (Tree.witness (53 / 192) false))
          (Tree.split
            (Tree.witness (-192 / 97) true)
            (Tree.split
              (Tree.witness (-96 / 49) true)
              (Tree.split
                (Tree.witness (25 / 96) false)
                (Tree.witness (-1) false))))))
      (Tree.witness (-1) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 185) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (13 / 48) false)
                (Tree.witness (-1) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-48 / 47) false)
                  (Tree.witness (1 / 4) false))
                (Tree.witness (-1) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 4) false)
                (Tree.witness (-1) false))
              (Tree.split
                (Tree.witness (17 / 64) false)
                (Tree.witness (-1) false))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-32 / 31) false)
                  (Tree.witness (47 / 192) false))
                (Tree.witness (-192 / 191) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-24 / 23) false)
                    (Tree.split
                      (Tree.witness (12 / 7) false)
                      (Tree.split
                        (Tree.witness (-64 / 61) false)
                        (Tree.witness (192 / 109) false))))
                  (Tree.split
                    (Tree.witness (1 / 4) false)
                    (Tree.split
                      (Tree.witness (64 / 39) false)
                      (Tree.witness (1 / 4) false))))
                (Tree.witness (-192 / 187) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-24 / 23) false)
                  (Tree.witness (11 / 48) false))
                (Tree.witness (-96 / 95) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-96 / 91) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-64 / 61) false)
                        (Tree.split
                          (Tree.witness (192 / 107) false)
                          (Tree.witness (-48 / 47) false)))
                      (Tree.split
                        (Tree.witness (-192 / 181) false)
                        (Tree.split
                          (Tree.witness (17 / 64) false)
                          (Tree.witness (-192 / 187) false)))))
                  (Tree.witness (15 / 64) false))
                (Tree.witness (-32 / 31) false))))))
      (Tree.witness (-1) false)))

private theorem cover5LLRRLLLLLLL : Exterior false true false (⟨(-1), (-3 / 4), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1), (-3 / 4), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 1 cover5LLRRLLLLLLLTree (by decide +kernel)

private def cover5LLRRLLLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-24 / 23) false)
        (Tree.split
          (Tree.witness (1 / 4) false)
          (Tree.split
            (Tree.split
              (Tree.witness (13 / 48) false)
              (Tree.split
                (Tree.witness (15 / 64) false)
                (Tree.witness (-96 / 95) false)))
            (Tree.witness (15 / 64) false))))
      (Tree.witness (-1) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 191) false)
            (Tree.split
              (Tree.witness (-192 / 191) false)
              (Tree.witness (-33 / 64) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 47) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1) false)
                    (Tree.witness (96 / 7) true))
                  (Tree.witness (-192 / 179) false))
                (Tree.witness (-1) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1) false)
                    (Tree.split
                      (Tree.witness (-96 / 95) false)
                      (Tree.split
                        (Tree.witness (-48 / 47) false)
                        (Tree.split
                          (Tree.witness (64 / 5) true)
                          (Tree.witness (-1) false)))))
                  (Tree.witness (1 / 4) false))
                (Tree.witness (-1) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-64 / 63) false)
                      (Tree.witness (-101 / 192) true))
                    (Tree.witness (12) true))
                  (Tree.split
                    (Tree.witness (49 / 192) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-192 / 181) false)
                        (Tree.split
                          (Tree.witness (25 / 96) false)
                          (Tree.witness (-192 / 187) false)))
                      (Tree.witness (47 / 192) false))))
                (Tree.witness (-192 / 191) false)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (49 / 192) false)
              (Tree.split
                (Tree.witness (47 / 192) false)
                (Tree.witness (-64 / 63) false)))
            (Tree.witness (47 / 192) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (23 / 96) false)
                (Tree.witness (-48 / 47) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (47 / 192) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (47 / 192) false)
                        (Tree.split
                          (Tree.witness (23 / 96) false)
                          (Tree.witness (-32 / 31) false)))
                      (Tree.witness (15 / 64) false)))
                  (Tree.witness (7 / 32) false))
                (Tree.witness (-24 / 23) false)))
            (Tree.split
              (Tree.witness (15 / 64) false)
              (Tree.split
                (Tree.witness (43 / 192) false)
                (Tree.witness (-16 / 15) false))))))
      (Tree.witness (-64 / 63) false)))

private theorem cover5LLRRLLLLLLR : Exterior false true false (⟨(-3 / 4), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 4), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 1 cover5LLRRLLLLLLRTree (by decide +kernel)


private theorem cover5LLRRLLLLLL : Exterior false true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(-1), (-3 / 4), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(-3 / 4), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 0 (hl.symm ▸ cover5LLRRLLLLLLL) (hr.symm ▸ cover5LLRRLLLLLLR)

private def cover5LLRRLLLLLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-32 / 15) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 47) true)
            (Tree.split
              (Tree.witness (-2) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 13) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (2) false)
                      (Tree.split
                        (Tree.witness (-16 / 15) false)
                        (Tree.witness (12) true)))
                    (Tree.witness (32 / 3) true)))
                (Tree.witness (-24 / 23) false))))
          (Tree.witness (192 / 97) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 31) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 17) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 107) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (47 / 192) false)
                          (Tree.witness (-64 / 59) false))
                        (Tree.witness (96 / 53) false)))
                    (Tree.witness (192 / 97) false)))
                (Tree.witness (-192 / 175) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 31) true)
                  (Tree.split
                    (Tree.witness (15 / 64) false)
                    (Tree.witness (-192 / 89) true)))
                (Tree.witness (-192 / 179) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-48 / 23) true)
                        (Tree.witness (32 / 17) false))
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (64 / 33) false)
                            (Tree.witness (23 / 96) false))
                          (Tree.witness (-24 / 23) false))
                        (Tree.split
                          (Tree.witness (64 / 33) false)
                          (Tree.witness (-192 / 181) false))))
                    (Tree.witness (192 / 97) false))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (47 / 192) false)
                        (Tree.witness (32 / 19) false))
                      (Tree.witness (15 / 64) false))
                    (Tree.split
                      (Tree.witness (32 / 17) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (48 / 25) false)
                          (Tree.witness (-32 / 15) true))
                        (Tree.witness (192 / 103) false)))))
                (Tree.witness (-12 / 11) false))))
          (Tree.split
            (Tree.witness (-96 / 43) true)
            (Tree.split
              (Tree.witness (-64 / 29) true)
              (Tree.split
                (Tree.witness (96 / 47) false)
                (Tree.witness (-24 / 11) true))))))
      (Tree.witness (-192 / 91) true)))

private theorem cover5LLRRLLLLLRL : Exterior false true false (⟨(-1), (-3 / 4), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1), (-3 / 4), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 cover5LLRRLLLLLRLTree (by decide +kernel)

private def cover5LLRRLLLLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-64 / 31) true)
        (Tree.split
          (Tree.witness (-32 / 15) true)
          (Tree.split
            (Tree.witness (-32 / 15) true)
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 7) true)
                (Tree.split
                  (Tree.witness (-32 / 15) true)
                  (Tree.witness (-13 / 64) true)))
              (Tree.witness (-48 / 23) true)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 47) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 47) true)
                (Tree.witness (-11 / 96) true))
              (Tree.witness (-96 / 89) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (47 / 192) false)
              (Tree.witness (-192 / 95) true))
            (Tree.split
              (Tree.witness (47 / 192) false)
              (Tree.witness (-48 / 43) false))))
        (Tree.split
          (Tree.witness (-64 / 29) true)
          (Tree.split
            (Tree.witness (-64 / 29) true)
            (Tree.split
              (Tree.witness (-31 / 192) true)
              (Tree.witness (-192 / 89) true))))))
    (Tree.witness (-48 / 23) true))

private theorem cover5LLRRLLLLLRRL : Exterior false true false (⟨(-3 / 4), (-1 / 2), (-1), (-3 / 4), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 4), (-1 / 2), (-1), (-3 / 4), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 cover5LLRRLLLLLRRLTree (by decide +kernel)

private def cover5LLRRLLLLLRRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 95) true)
          (Tree.witness (12) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 91) false)
            (Tree.split
              (Tree.witness (-192 / 181) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-16 / 15) false)
                  (Tree.witness (-64 / 59) false))
                (Tree.witness (-48 / 47) false))))
          (Tree.witness (-192 / 91) true)))
      (Tree.witness (-32 / 31) false))
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 13) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 5) true)
                (Tree.witness (-192 / 187) false))
              (Tree.witness (12) true))
            (Tree.split
              (Tree.split
                (Tree.witness (12) true)
                (Tree.witness (-32 / 31) false))
              (Tree.witness (12) true)))
          (Tree.witness (32 / 3) true)))
      (Tree.witness (-96 / 91) false)))

private theorem cover5LLRRLLLLLRRRLLLL : Exterior false true false (⟨(-3 / 4), (-5 / 8), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 4), (-5 / 8), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) 1 cover5LLRRLLLLLRRRLLLLTree (by decide +kernel)

private def cover5LLRRLLLLLRRRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 97) true)
              (Tree.witness (12) true))
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 5) true)
                (Tree.witness (-48 / 47) false))
              (Tree.witness (192 / 17) true)))
          (Tree.witness (192 / 17) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 95) true)
                  (Tree.witness (11 / 48) false))
                (Tree.witness (-192 / 187) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 5) true)
                  (Tree.witness (11 / 48) false))
                (Tree.witness (-32 / 31) false)))
            (Tree.split
              (Tree.witness (47 / 192) false)
              (Tree.split
                (Tree.witness (15 / 64) false)
                (Tree.witness (-64 / 61) false))))
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 23) true)
              (Tree.witness (192 / 23) true))
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 11) true)
                (Tree.witness (-96 / 47) true))
              (Tree.split
                (Tree.witness (32 / 3) true)
                (Tree.split
                  (Tree.witness (-192 / 91) true)
                  (Tree.split
                    (Tree.witness (15 / 64) false)
                    (Tree.witness (-192 / 89) true))))))))
      (Tree.witness (-96 / 47) true))
    (Tree.split
      (Tree.split
        (Tree.witness (96 / 7) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (12) true)
                (Tree.witness (-24 / 23) false))
              (Tree.witness (192 / 17) true))
            (Tree.split
              (Tree.split
                (Tree.witness (47 / 192) false)
                (Tree.witness (-16 / 15) false))
              (Tree.witness (32 / 3) true)))
          (Tree.witness (192 / 19) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 47) false)
          (Tree.witness (48 / 5) true))
        (Tree.witness (-64 / 59) false))))

private theorem cover5LLRRLLLLLRRRLLLR : Exterior false true false (⟨(-5 / 8), (-1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 8), (-1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) 1 cover5LLRRLLLLLRRRLLLRTree (by decide +kernel)


private theorem cover5LLRRLLLLLRRRLLL : Exterior false true false (⟨(-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) 0 = (⟨(-3 / 4), (-5 / 8), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) 0 = (⟨(-5 / 8), (-1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRLLLLLRRRLLLL) (hr.symm ▸ cover5LLRRLLLLLRRRLLLR)

private def cover5LLRRLLLLLRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (96 / 11) true)
        (Tree.witness (-48 / 23) true))
      (Tree.split
        (Tree.witness (192 / 19) true)
        (Tree.split
          (Tree.witness (192 / 19) true)
          (Tree.witness (-192 / 85) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 23) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 23) true)
            (Tree.witness (192 / 23) true))
          (Tree.witness (-24 / 11) true)))
      (Tree.witness (96 / 13) true)))

private theorem cover5LLRRLLLLLRRRLLR : Exterior false true false (⟨(-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 0 cover5LLRRLLLLLRRRLLRTree (by decide +kernel)


private theorem cover5LLRRLLLLLRRRLL : Exterior false true false (⟨(-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) 4 = (⟨(-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) 4 = (⟨(-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) 4 (hl.symm ▸ cover5LLRRLLLLLRRRLLL) (hr.symm ▸ cover5LLRRLLLLLRRRLLR)

private def cover5LLRRLLLLLRRRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 47) true)
              (Tree.split
                (Tree.witness (47 / 192) false)
                (Tree.witness (-24 / 23) false)))
            (Tree.witness (23 / 96) false))
          (Tree.split
            (Tree.witness (-192 / 91) true)
            (Tree.split
              (Tree.witness (-48 / 23) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (23 / 96) false)
                    (Tree.witness (-32 / 15) true))
                  (Tree.witness (11 / 48) false))
                (Tree.witness (-32 / 29) false)))))
        (Tree.witness (15 / 64) false))
      (Tree.witness (-64 / 59) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (23 / 96) false)
                    (Tree.witness (192 / 19) true))
                  (Tree.witness (11 / 48) false))
                (Tree.witness (-64 / 61) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (12) true)
                  (Tree.witness (15 / 64) false))
                (Tree.witness (-16 / 15) false)))
            (Tree.split
              (Tree.witness (49 / 192) false)
              (Tree.split
                (Tree.witness (23 / 96) false)
                (Tree.witness (-96 / 89) false))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 95) false)
                (Tree.witness (-32 / 29) false))
              (Tree.witness (96 / 49) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 3) true)
                  (Tree.witness (15 / 64) false))
                (Tree.split
                  (Tree.witness (-32 / 29) false)
                  (Tree.split
                    (Tree.witness (11 / 48) false)
                    (Tree.witness (-24 / 11) true))))
              (Tree.split
                (Tree.witness (32 / 3) true)
                (Tree.split
                  (Tree.witness (32 / 3) true)
                  (Tree.split
                    (Tree.witness (-32 / 29) false)
                    (Tree.witness (64 / 7) true)))))))
        (Tree.split
          (Tree.witness (43 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (43 / 192) false)
                (Tree.split
                  (Tree.witness (-192 / 89) true)
                  (Tree.witness (41 / 192) false)))
              (Tree.split
                (Tree.witness (15 / 64) false)
                (Tree.split
                  (Tree.witness (64 / 35) false)
                  (Tree.witness (7 / 32) false))))
            (Tree.witness (43 / 192) false))))
      (Tree.witness (-32 / 29) false)))

private theorem cover5LLRRLLLLLRRRLRLL : Exterior false true false (⟨(-3 / 4), (-5 / 8), (-3 / 4), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 4), (-5 / 8), (-3 / 4), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4)⟩ : Box) 1 cover5LLRRLLLLLRRRLRLLTree (by decide +kernel)

private def cover5LLRRLLLLLRRRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (43 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (11 / 48) false)
                (Tree.witness (-64 / 31) true))
              (Tree.split
                (Tree.witness (15 / 64) false)
                (Tree.witness (-192 / 89) true)))
            (Tree.witness (43 / 192) false)))
        (Tree.witness (13 / 64) false))
      (Tree.witness (-192 / 173) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15 / 64) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 3) true)
                  (Tree.witness (41 / 192) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (23 / 96) false)
                    (Tree.witness (64 / 7) true))
                  (Tree.witness (43 / 192) false)))
              (Tree.split
                (Tree.witness (192 / 19) true)
                (Tree.split
                  (Tree.witness (32 / 3) true)
                  (Tree.witness (23 / 96) false))))
            (Tree.split
              (Tree.witness (11 / 48) false)
              (Tree.split
                (Tree.witness (43 / 192) false)
                (Tree.split
                  (Tree.witness (192 / 19) true)
                  (Tree.witness (5 / 24) false))))))
        (Tree.witness (5 / 24) false))
      (Tree.witness (-192 / 169) false)))

private theorem cover5LLRRLLLLLRRRLRLR : Exterior false true false (⟨(-5 / 8), (-1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 8), (-1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4)⟩ : Box) 1 cover5LLRRLLLLLRRRLRLRTree (by decide +kernel)


private theorem cover5LLRRLLLLLRRRLRL : Exterior false true false (⟨(-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4)⟩ : Box) 0 = (⟨(-3 / 4), (-5 / 8), (-3 / 4), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4)⟩ : Box) 0 = (⟨(-5 / 8), (-1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRLLLLLRRRLRLL) (hr.symm ▸ cover5LLRRLLLLLRRRLRLR)

private def cover5LLRRLLLLLRRRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-16 / 7) true)
        (Tree.witness (-7 / 48) true))
      (Tree.witness (-24 / 11) true))
    (Tree.split
      (Tree.witness (96 / 53) false)
      (Tree.witness (-16 / 7) true)))

private theorem cover5LLRRLLLLLRRRLRRL : Exterior false true false (⟨(-3 / 4), (-5 / 8), (-3 / 4), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 4), (-5 / 8), (-3 / 4), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) 1 cover5LLRRLLLLLRRRLRRLTree (by decide +kernel)

private def cover5LLRRLLLLLRRRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 29) true)
            (Tree.split
              (Tree.witness (192 / 23) true)
              (Tree.witness (-24 / 11) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-31 / 192) true)
              (Tree.witness (-192 / 89) true))
            (Tree.split
              (Tree.witness (8) true)
              (Tree.split
                (Tree.witness (8) true)
                (Tree.split
                  (Tree.witness (41 / 192) false)
                  (Tree.witness (-1 / 6) true))))))
        (Tree.witness (-11 / 64) true))
      (Tree.witness (-5 / 32) true))
    (Tree.witness (-192 / 85) true))

private theorem cover5LLRRLLLLLRRRLRRRL : Exterior false true false (⟨(-5 / 8), (-1 / 2), (-3 / 4), (-5 / 8), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 8), (-1 / 2), (-3 / 4), (-5 / 8), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) 2 cover5LLRRLLLLLRRRLRRRLTree (by decide +kernel)

private def cover5LLRRLLLLLRRRLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (8) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-29 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (41 / 192) false)
                  (Tree.witness (-5 / 32) true))
                (Tree.witness (-5 / 32) true)))
            (Tree.split
              (Tree.witness (192 / 25) true)
              (Tree.split
                (Tree.witness (8) true)
                (Tree.witness (5 / 24) false))))
          (Tree.witness (41 / 192) false))
        (Tree.witness (48 / 25) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 89) true)
            (Tree.split
              (Tree.witness (8) true)
              (Tree.witness (-192 / 175) false)))
          (Tree.split
            (Tree.witness (-96 / 43) true)
            (Tree.split
              (Tree.witness (192 / 25) true)
              (Tree.witness (-192 / 173) false))))
        (Tree.split
          (Tree.witness (64 / 33) false)
          (Tree.split
            (Tree.witness (-16 / 7) true)
            (Tree.witness (96 / 13) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 43) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 85) false)
                  (Tree.witness (48 / 25) false))
                (Tree.split
                  (Tree.witness (5 / 24) false)
                  (Tree.witness (192 / 107) false)))
              (Tree.witness (-48 / 43) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (13 / 64) false)
                  (Tree.witness (-16 / 7) true))
                (Tree.witness (19 / 96) false))
              (Tree.witness (-64 / 57) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (5 / 24) false)
                  (Tree.split
                    (Tree.witness (64 / 35) false)
                    (Tree.witness (41 / 192) false)))
                (Tree.witness (19 / 96) false))
              (Tree.witness (-96 / 85) false))))
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 85) true)
            (Tree.witness (64 / 35) false))
          (Tree.split
            (Tree.witness (-96 / 41) true)
            (Tree.split
              (Tree.witness (192 / 103) false)
              (Tree.witness (-96 / 41) true)))))))

private theorem cover5LLRRLLLLLRRRLRRRR : Exterior false true false (⟨(-5 / 8), (-1 / 2), (-5 / 8), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 8), (-1 / 2), (-5 / 8), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) 2 cover5LLRRLLLLLRRRLRRRRTree (by decide +kernel)


private theorem cover5LLRRLLLLLRRRLRRR : Exterior false true false (⟨(-5 / 8), (-1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) := by
  have hl : left (⟨(-5 / 8), (-1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) 1 = (⟨(-5 / 8), (-1 / 2), (-3 / 4), (-5 / 8), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 8), (-1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) 1 = (⟨(-5 / 8), (-1 / 2), (-5 / 8), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 8), (-1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) 1 (hl.symm ▸ cover5LLRRLLLLLRRRLRRRL) (hr.symm ▸ cover5LLRRLLLLLRRRLRRRR)


private theorem cover5LLRRLLLLLRRRLRR : Exterior false true false (⟨(-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) := by
  have hl : left (⟨(-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) 0 = (⟨(-3 / 4), (-5 / 8), (-3 / 4), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) 0 = (⟨(-5 / 8), (-1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) 0 (hl.symm ▸ cover5LLRRLLLLLRRRLRRL) (hr.symm ▸ cover5LLRRLLLLLRRRLRRR)


private theorem cover5LLRRLLLLLRRRLR : Exterior false true false (⟨(-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) 4 = (⟨(-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) 4 = (⟨(-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) 4 (hl.symm ▸ cover5LLRRLLLLLRRRLRL) (hr.symm ▸ cover5LLRRLLLLLRRRLRR)


private theorem cover5LLRRLLLLLRRRL : Exterior false true false (⟨(-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 = (⟨(-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 = (⟨(-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 (hl.symm ▸ cover5LLRRLLLLLRRRLL) (hr.symm ▸ cover5LLRRLLLLLRRRLR)

private def cover5LLRRLLLLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-48 / 47) false)
      (Tree.split
        (Tree.witness (-192 / 91) true)
        (Tree.split
          (Tree.witness (-48 / 23) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 179) false)
                (Tree.witness (8) true))
              (Tree.witness (-24 / 11) true))
            (Tree.witness (-192 / 179) false)))))
    (Tree.witness (-192 / 167) false))

private theorem cover5LLRRLLLLLRRRR : Exterior false true false (⟨(-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 cover5LLRRLLLLLRRRRTree (by decide +kernel)


private theorem cover5LLRRLLLLLRRR : Exterior false true false (⟨(-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 = (⟨(-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 = (⟨(-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 (hl.symm ▸ cover5LLRRLLLLLRRRL) (hr.symm ▸ cover5LLRRLLLLLRRRR)


private theorem cover5LLRRLLLLLRR : Exterior false true false (⟨(-3 / 4), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-3 / 4), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 = (⟨(-3 / 4), (-1 / 2), (-1), (-3 / 4), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 4), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 = (⟨(-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 4), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 (hl.symm ▸ cover5LLRRLLLLLRRL) (hr.symm ▸ cover5LLRRLLLLLRRR)


private theorem cover5LLRRLLLLLR : Exterior false true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 = (⟨(-1), (-3 / 4), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 = (⟨(-3 / 4), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 (hl.symm ▸ cover5LLRRLLLLLRL) (hr.symm ▸ cover5LLRRLLLLLRR)


private theorem cover5LLRRLLLLL : Exterior false true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover5LLRRLLLLLL) (hr.symm ▸ cover5LLRRLLLLLR)

private def cover5LLRRLLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (15 / 64) false)
        (Tree.split
          (Tree.witness (-64 / 63) false)
          (Tree.witness (23 / 96) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (47 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (11 / 48) false)
                (Tree.split
                  (Tree.witness (43 / 192) false)
                  (Tree.split
                    (Tree.witness (-16 / 15) false)
                    (Tree.witness (7 / 32) false))))
              (Tree.witness (43 / 192) false)))
          (Tree.witness (41 / 192) false))
        (Tree.split
          (Tree.witness (-24 / 23) false)
          (Tree.split
            (Tree.witness (1 / 4) false)
            (Tree.split
              (Tree.witness (96 / 77) false)
              (Tree.witness (43 / 192) false))))))
    (Tree.split
      (Tree.split
        (Tree.witness (7 / 32) false)
        (Tree.split
          (Tree.witness (-24 / 23) false)
          (Tree.witness (7 / 32) false)))
      (Tree.split
        (Tree.witness (43 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 185) false)
              (Tree.witness (23 / 96) false))
            (Tree.witness (-192 / 179) false))
          (Tree.witness (7 / 32) false)))))

private theorem cover5LLRRLLLLRL : Exterior false true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 0 cover5LLRRLLLLRLTree (by decide +kernel)

private def cover5LLRRLLLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 89) true)
            (Tree.witness (-19 / 192) true))
          (Tree.witness (-29 / 192) true))
        (Tree.witness (-7 / 48) true))
      (Tree.witness (-192 / 89) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-5 / 48) true)
                (Tree.witness (-192 / 91) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (11 / 48) false)
                    (Tree.witness (16 / 9) false))
                  (Tree.witness (-5 / 48) true))
                (Tree.split
                  (Tree.witness (-192 / 89) true)
                  (Tree.split
                    (Tree.witness (41 / 192) false)
                    (Tree.witness (-96 / 43) true)))))
            (Tree.split
              (Tree.split
                (Tree.witness (-11 / 96) true)
                (Tree.split
                  (Tree.witness (-192 / 173) false)
                  (Tree.witness (-7 / 64) true)))
              (Tree.split
                (Tree.witness (43 / 192) false)
                (Tree.split
                  (Tree.witness (-8 / 7) false)
                  (Tree.witness (5 / 24) false)))))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 85) true)
              (Tree.split
                (Tree.witness (32 / 17) false)
                (Tree.witness (-50000000 / 18699419) true)))
            (Tree.split
              (Tree.witness (-25 / 192) true)
              (Tree.split
                (Tree.witness (-25 / 192) true)
                (Tree.witness (-192 / 83) true)))))
        (Tree.split
          (Tree.witness (37 / 192) false)
          (Tree.witness (-29 / 192) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-12 / 11) false)
          (Tree.witness (-50000000 / 18699419) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 89) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 85) false)
                  (Tree.witness (37 / 192) false))
                (Tree.witness (-50000000 / 18699419) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (19 / 96) false)
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.split
                (Tree.witness (19 / 96) false)
                (Tree.witness (-12 / 11) false))))
          (Tree.witness (-50000000 / 18699419) true)))))

private theorem cover5LLRRLLLLRRL : Exterior false true false (⟨(-1), (-3 / 4), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1), (-3 / 4), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 1 cover5LLRRLLLLRRLTree (by decide +kernel)

private def cover5LLRRLLLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-7 / 64) true)
      (Tree.split
        (Tree.witness (-24 / 11) true)
        (Tree.split
          (Tree.witness (5 / 24) false)
          (Tree.witness (-50000000 / 18699419) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (43 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-7 / 48) true)
              (Tree.split
                (Tree.witness (-7 / 48) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-16 / 7) true)
                      (Tree.split
                        (Tree.witness (-192 / 85) true)
                        (Tree.split
                          (Tree.split
                            (Tree.split
                              (Tree.witness (13 / 64) false)
                              (Tree.witness (-7 / 48) true))
                            (Tree.witness (-29 / 192) true))
                          (Tree.witness (-192 / 169) false))))
                    (Tree.witness (-64 / 27) true))
                  (Tree.witness (-7 / 48) true))))
            (Tree.split
              (Tree.witness (-5 / 32) true)
              (Tree.split
                (Tree.witness (-29 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (41 / 192) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-17 / 96) true)
                        (Tree.split
                          (Tree.witness (-11 / 64) true)
                          (Tree.witness (-96 / 41) true)))
                      (Tree.split
                        (Tree.witness (-35 / 192) true)
                        (Tree.split
                          (Tree.witness (-17 / 96) true)
                          (Tree.split
                            (Tree.witness (-12 / 5) true)
                            (Tree.witness (-17 / 96) true))))))
                  (Tree.witness (-29 / 192) true))))))
        (Tree.witness (-11 / 96) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 43) false)
          (Tree.split
            (Tree.witness (-32 / 27) false)
            (Tree.split
              (Tree.witness (-192 / 85) true)
              (Tree.witness (-6 / 5) false))))
        (Tree.split
          (Tree.witness (13 / 64) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (-13 / 96) true)
                (Tree.witness (-50000000 / 18699419) true)))
            (Tree.split
              (Tree.witness (-9 / 64) true)
              (Tree.split
                (Tree.witness (-7 / 48) true)
                (Tree.witness (-50000000 / 38852541) false))))))))

private theorem cover5LLRRLLLLRRR : Exterior false true false (⟨(-3 / 4), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 4), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 1 cover5LLRRLLLLRRRTree (by decide +kernel)


private theorem cover5LLRRLLLLRR : Exterior false true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 0 = (⟨(-1), (-3 / 4), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 0 = (⟨(-3 / 4), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 0 (hl.symm ▸ cover5LLRRLLLLRRL) (hr.symm ▸ cover5LLRRLLLLRRR)


private theorem cover5LLRRLLLLR : Exterior false true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover5LLRRLLLLRL) (hr.symm ▸ cover5LLRRLLLLRR)


private theorem cover5LLRRLLLL : Exterior false true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover5LLRRLLLLL) (hr.symm ▸ cover5LLRRLLLLR)

private def cover5LLRRLLLRTree : Tree :=
  (Tree.witness (-192 / 169) false)

private theorem cover5LLRRLLLR : Exterior false true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) 3 cover5LLRRLLLRTree (by decide +kernel)


private theorem cover5LLRRLLL : Exterior false true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover5LLRRLLLL) (hr.symm ▸ cover5LLRRLLLR)

public theorem cover5LLRRLLL_checked : Exterior false true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) := cover5LLRRLLL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLLTree : Tree :=
  (Tree.witness (-60607241 / 100000000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (65 / 256), (131 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (65 / 256), (131 / 512)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLLLLLTree : Tree :=
  (Tree.witness (-50000000 / 38852541) false)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLLLLL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (131 / 512), (263 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLLLLRLTree : Tree :=
  (Tree.witness (-192 / 149) false)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLLLLRL : Exterior false true false (⟨(-23 / 128), (-367 / 2048), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-367 / 2048), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLLLLRRLTree : Tree :=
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
                (Tree.witness (-192 / 149) false))
              (Tree.witness (-50000000 / 38852541) false))))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-1638027 / 6250000) true)))))))
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-1638027 / 6250000) true)))))))
    (Tree.witness (-50000000 / 38852541) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLLLLRRL : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLLLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLLLLRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.witness (-192 / 149) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-192 / 149) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (25000000 / 5300587) true))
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
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-60607241 / 100000000) true))))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLLLLRRRLL : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (263 / 512), (1053 / 2048), (37 / 64), (1185 / 2048), (263 / 1024), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (263 / 512), (1053 / 2048), (37 / 64), (1185 / 2048), (263 / 1024), (33 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLLLLRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLLLLRRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-192 / 149) false)
    (Tree.split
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
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (-50000000 / 38852541) false)))
      (Tree.split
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
                      (Tree.witness (-192 / 149) false))
                    (Tree.witness (-50000000 / 38852541) false)))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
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
                (Tree.witness (-192 / 149) false)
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
                    (Tree.witness (-60607241 / 100000000) true))))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-192 / 149) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true)))))
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (-192 / 149) false))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLLLLRRRLR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (263 / 512), (1053 / 2048), (1185 / 2048), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (263 / 512), (1053 / 2048), (1185 / 2048), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLLLLRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLLLLRRRL : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (263 / 512), (1053 / 2048), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (263 / 512), (1053 / 2048), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) 3 = (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (263 / 512), (1053 / 2048), (37 / 64), (1185 / 2048), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (263 / 512), (1053 / 2048), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) 3 = (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (263 / 512), (1053 / 2048), (1185 / 2048), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (263 / 512), (1053 / 2048), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLLLLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLLLLRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLLLLRRRRTree : Tree :=
  (Tree.witness (-50000000 / 38852541) false)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLLLLRRRR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (1053 / 2048), (527 / 1024), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (1053 / 2048), (527 / 1024), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLLLLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLLLLRRR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) 2 = (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (263 / 512), (1053 / 2048), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) 2 = (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (1053 / 2048), (527 / 1024), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLLLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLLLLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLLLLRR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) 1 = (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) 1 = (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLLLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLLLLR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) 0 = (⟨(-23 / 128), (-367 / 2048), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) 0 = (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLLLL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (131 / 512), (33 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (131 / 512), (33 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (131 / 512), (33 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLLLRLTree : Tree :=
  (Tree.witness (-50000000 / 38852541) false)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLLLRL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (131 / 512), (263 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (131 / 512), (263 / 1024)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLLLRRLTree : Tree :=
  (Tree.witness (-50000000 / 38852541) false)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLLLRRL : Exterior false true false (⟨(-23 / 128), (-367 / 2048), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-367 / 2048), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.witness (-50000000 / 38852541) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLLLRRRL : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLLLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLLLRRRRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-50000000 / 38852541) false)
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 149) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-192 / 149) false))
          (Tree.witness (-50000000 / 38852541) false)))
      (Tree.split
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
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (-50000000 / 38852541) false))))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-192 / 149) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (5 / 32) false))
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-192 / 149) false)))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-1638027 / 6250000) true)))))))
            (Tree.split
              (Tree.witness (-192 / 149) false)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-192 / 149) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.split
                        (Tree.witness (-50000000 / 38852541) false)
                        (Tree.witness (-1638027 / 6250000) true))))))))
          (Tree.witness (-192 / 149) false)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLLLRRRRLL : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (263 / 512), (1053 / 2048), (593 / 1024), (1187 / 2048), (263 / 1024), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (263 / 512), (1053 / 2048), (593 / 1024), (1187 / 2048), (263 / 1024), (33 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLLLRRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLLLRRRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-50000000 / 38852541) false)
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (5 / 32) false)))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-50000000 / 38852541) false)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLLLRRRRLR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (263 / 512), (1053 / 2048), (1187 / 2048), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (263 / 512), (1053 / 2048), (1187 / 2048), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLLLRRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLLLRRRRL : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (263 / 512), (1053 / 2048), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (263 / 512), (1053 / 2048), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) 3 = (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (263 / 512), (1053 / 2048), (593 / 1024), (1187 / 2048), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (263 / 512), (1053 / 2048), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) 3 = (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (263 / 512), (1053 / 2048), (1187 / 2048), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (263 / 512), (1053 / 2048), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLLLRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLLLRRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLLLRRRRRTree : Tree :=
  (Tree.witness (-50000000 / 38852541) false)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLLLRRRRR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (1053 / 2048), (527 / 1024), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (1053 / 2048), (527 / 1024), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLLLRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLLLRRRR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) 2 = (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (263 / 512), (1053 / 2048), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) 2 = (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (1053 / 2048), (527 / 1024), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLLLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLLLRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLLLRRR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) 1 = (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) 1 = (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLLLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLLLRR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) 0 = (⟨(-23 / 128), (-367 / 2048), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) 0 = (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLLLR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLLL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 3 = (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 3 = (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLLRTree : Tree :=
  (Tree.witness (-50000000 / 38852541) false)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLLR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (527 / 1024), (33 / 64), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (527 / 1024), (33 / 64), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 2 = (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 2 = (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (527 / 1024), (33 / 64), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-50000000 / 38852541) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-192 / 149) false))
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-50000000 / 38852541) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (25000000 / 5300587) true)))))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLRLL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (131 / 512), (33 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLRLRLTree : Tree :=
  (Tree.witness (-50000000 / 38852541) false)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLRLRL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (131 / 512), (263 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (131 / 512), (263 / 1024)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLRLRRLTree : Tree :=
  (Tree.witness (-50000000 / 38852541) false)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLRLRRL : Exterior false true false (⟨(-23 / 128), (-367 / 2048), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-367 / 2048), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-192 / 149) false))
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-50000000 / 38852541) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.witness (-192 / 149) false))
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.split
                          (Tree.witness (192 / 41) true)
                          (Tree.split
                            (Tree.witness (-60607241 / 100000000) true)
                            (Tree.witness (-1638027 / 6250000) true))))
                      (Tree.witness (25000000 / 5300587) true)))))
              (Tree.witness (-192 / 149) false))
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-60607241 / 100000000) true)))))
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (-192 / 149) false)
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
                          (Tree.witness (5 / 32) false))
                        (Tree.witness (-50000000 / 38852541) false))
                      (Tree.witness (192 / 41) true))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-192 / 149) false))
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.split
                          (Tree.witness (192 / 41) true)
                          (Tree.witness (15679283 / 100000000) false))))))
                (Tree.witness (5 / 32) false))
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.witness (15679283 / 100000000) false))))
              (Tree.witness (-50000000 / 38852541) false))))))
    (Tree.witness (-50000000 / 38852541) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLRLRRRL : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-393 / 1024), (-785 / 2048), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-183 / 1024), (-393 / 1024), (-785 / 2048), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLRLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLRLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (-192 / 149) false)
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (25000000 / 5300587) true)))))
    (Tree.witness (-50000000 / 38852541) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLRLRRRR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-785 / 2048), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-183 / 1024), (-785 / 2048), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLRLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLRLRRR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-367 / 2048), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) 1 = (⟨(-367 / 2048), (-183 / 1024), (-393 / 1024), (-785 / 2048), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-367 / 2048), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) 1 = (⟨(-367 / 2048), (-183 / 1024), (-785 / 2048), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-367 / 2048), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLRLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLRLRR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) 0 = (⟨(-23 / 128), (-367 / 2048), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) 0 = (⟨(-367 / 2048), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLRLR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLRL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 3 = (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 3 = (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLRRTree : Tree :=
  (Tree.witness (-50000000 / 38852541) false)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLRR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 2 = (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 2 = (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 1 = (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 1 = (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRRLLLLTree : Tree :=
  (Tree.witness (-60607241 / 100000000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRRLLLL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (131 / 512), (263 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRRLLLRLLLTree : Tree :=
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
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-60607241 / 100000000) true))))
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
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (15679283 / 100000000) false))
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
                (Tree.witness (-192 / 149) false)
                (Tree.witness (-1638027 / 6250000) true)))))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRRLLLRLLL : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-197 / 512), (-787 / 2048), (263 / 512), (1053 / 2048), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-365 / 2048), (-197 / 512), (-787 / 2048), (263 / 512), (1053 / 2048), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRRLLLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRRLLLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.witness (-192 / 149) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRRLLLRLLR : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-197 / 512), (-787 / 2048), (1053 / 2048), (527 / 1024), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-365 / 2048), (-197 / 512), (-787 / 2048), (1053 / 2048), (527 / 1024), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRRLLLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRRLLLRLL : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-197 / 512), (-787 / 2048), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-365 / 2048), (-197 / 512), (-787 / 2048), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) 2 = (⟨(-183 / 1024), (-365 / 2048), (-197 / 512), (-787 / 2048), (263 / 512), (1053 / 2048), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-365 / 2048), (-197 / 512), (-787 / 2048), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) 2 = (⟨(-183 / 1024), (-365 / 2048), (-197 / 512), (-787 / 2048), (1053 / 2048), (527 / 1024), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-365 / 2048), (-197 / 512), (-787 / 2048), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRRLLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRRLLLRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRRLLLRLRTree : Tree :=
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
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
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
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (-60607241 / 100000000) true))
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true)))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.witness (-60607241 / 100000000) true)))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (-60607241 / 100000000) true))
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
            (Tree.witness (-60607241 / 100000000) true)))))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRRLLLRLR : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-787 / 2048), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-365 / 2048), (-787 / 2048), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRRLLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRRLLLRL : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-365 / 2048), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) 1 = (⟨(-183 / 1024), (-365 / 2048), (-197 / 512), (-787 / 2048), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-365 / 2048), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) 1 = (⟨(-183 / 1024), (-365 / 2048), (-787 / 2048), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-365 / 2048), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRRLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRRLLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRRLLLRRTree : Tree :=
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
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (15679283 / 100000000) false))))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRRLLLRR : Exterior false true false (⟨(-365 / 2048), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-365 / 2048), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRRLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRRLLLR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) 0 = (⟨(-183 / 1024), (-365 / 2048), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) 0 = (⟨(-365 / 2048), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRRLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRRLLL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (131 / 512), (33 / 128)⟩ : Box) 4 = (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (131 / 512), (33 / 128)⟩ : Box) 4 = (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (131 / 512), (33 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRRLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRRLLRLTree : Tree :=
  (Tree.witness (15679283 / 100000000) false)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRRLLRL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (131 / 512), (263 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (131 / 512), (263 / 1024)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRRLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true)))))
          (Tree.witness (5 / 32) false)))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.witness (-192 / 149) false)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRRLLRRLL : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-197 / 512), (-787 / 2048), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-365 / 2048), (-197 / 512), (-787 / 2048), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRRLLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRRLLRRLRTree : Tree :=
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
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (5 / 32) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (192 / 41) true)
                          (Tree.split
                            (Tree.witness (15679283 / 100000000) false)
                            (Tree.witness (25000000 / 5300587) true)))
                        (Tree.split
                          (Tree.witness (-60607241 / 100000000) true)
                          (Tree.split
                            (Tree.witness (-60607241 / 100000000) true)
                            (Tree.witness (-1638027 / 6250000) true)))))
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-60607241 / 100000000) true))))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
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
                    (Tree.witness (15679283 / 100000000) false))))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 149) false)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-60607241 / 100000000) true))))))
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-60607241 / 100000000) true)))))
      (Tree.witness (5 / 32) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRRLLRRLR : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-787 / 2048), (-393 / 1024), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-365 / 2048), (-787 / 2048), (-393 / 1024), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRRLLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRRLLRRL : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-365 / 2048), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) 1 = (⟨(-183 / 1024), (-365 / 2048), (-197 / 512), (-787 / 2048), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-365 / 2048), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) 1 = (⟨(-183 / 1024), (-365 / 2048), (-787 / 2048), (-393 / 1024), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-365 / 2048), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRRLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRRLLRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRRLLRRRTree : Tree :=
  (Tree.split
    (Tree.witness (5 / 32) false)
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRRLLRRR : Exterior false true false (⟨(-365 / 2048), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-365 / 2048), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRRLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRRLLRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) 0 = (⟨(-183 / 1024), (-365 / 2048), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) 0 = (⟨(-365 / 2048), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRRLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRRLLR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 4 = (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 4 = (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRRLL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 3 = (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 3 = (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-60607241 / 100000000) true)
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRRLR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (527 / 1024), (33 / 64), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (527 / 1024), (33 / 64), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRRL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 2 = (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 2 = (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (527 / 1024), (33 / 64), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRRRTree : Tree :=
  (Tree.split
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
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-60607241 / 100000000) true)
                            (Tree.split
                              (Tree.witness (192 / 41) true)
                              (Tree.witness (-60607241 / 100000000) true)))
                          (Tree.split
                            (Tree.witness (15679283 / 100000000) false)
                            (Tree.split
                              (Tree.split
                                (Tree.split
                                  (Tree.witness (5 / 32) false)
                                  (Tree.witness (-60607241 / 100000000) true))
                                (Tree.witness (-60607241 / 100000000) true))
                              (Tree.witness (15679283 / 100000000) false))))
                        (Tree.witness (-60607241 / 100000000) true))
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-60607241 / 100000000) true))
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-60607241 / 100000000) true)))
                    (Tree.witness (15679283 / 100000000) false))))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 1 = (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 1 = (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 0 = (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 0 = (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (65 / 256), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (65 / 256), (33 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (65 / 256), (131 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (65 / 256), (33 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (65 / 256), (33 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRRTree : Tree :=
  (Tree.split
    (Tree.witness (-50000000 / 38852541) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.split
                          (Tree.witness (-50000000 / 38852541) false)
                          (Tree.witness (15679283 / 100000000) false)))
                      (Tree.witness (15679283 / 100000000) false))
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
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.split
                          (Tree.witness (-50000000 / 38852541) false)
                          (Tree.witness (5 / 32) false)))
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.split
                          (Tree.witness (-50000000 / 38852541) false)
                          (Tree.split
                            (Tree.split
                              (Tree.witness (15679283 / 100000000) false)
                              (Tree.witness (-50000000 / 38852541) false))
                            (Tree.witness (-39 / 64) true))))
                      (Tree.witness (5 / 32) false))
                    (Tree.witness (-50000000 / 38852541) false)))))
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.witness (-50000000 / 38852541) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (5 / 32) false)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-50000000 / 38852541) false)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) 3 = (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) 3 = (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRRR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRR_checked : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRR
private def cover7LLRLRRRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-64 / 49) false)
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-49 / 192) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (25 / 192) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 71) false)
                  (Tree.split
                    (Tree.witness (-192 / 139) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (-64 / 47) false))
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (23 / 192) false)
                            (Tree.witness (-1638027 / 6250000) true))
                          (Tree.witness (1 / 8) false))
                        (Tree.witness (-48 / 35) false)))))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (11 / 96) false))))))
          (Tree.witness (23 / 192) false)))
      (Tree.witness (11 / 96) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 143) false)
        (Tree.split
          (Tree.witness (-64 / 47) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 67) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-192 / 139) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (7 / 64) false)
                  (Tree.split
                    (Tree.witness (-48 / 35) false)
                    (Tree.witness (19 / 192) false)))
                (Tree.witness (5 / 48) false))
              (Tree.witness (-48 / 35) false)))))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-49 / 192) true)
              (Tree.witness (-48 / 35) false))
            (Tree.witness (-96 / 67) false))
          (Tree.witness (19 / 192) false)))))

private theorem cover7LLRLRRRRLLRL : Exterior false false false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 2 cover7LLRLRRRRLLRLTree (by decide +kernel)

private def cover7LLRLRRRRLLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.witness (-17 / 24) true)
          (Tree.witness (15679283 / 100000000) false)))
      (Tree.witness (-47 / 64) true))
    (Tree.witness (-143 / 192) true))

private theorem cover7LLRLRRRRLLRRLLL : Exterior false false false (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (0), (1 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (0), (1 / 4)⟩ : Box) 0 cover7LLRLRRRRLLRRLLLTree (by decide +kernel)

private def cover7LLRLRRRRLLRRLLRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.witness (-32 / 23) false)
          (Tree.witness (15679283 / 100000000) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (25 / 192) false)
                (Tree.witness (32 / 7) true))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 71) false)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 35) false)
                (Tree.split
                  (Tree.witness (48 / 11) true)
                  (Tree.witness (-96 / 71) false)))
              (Tree.split
                (Tree.witness (1 / 8) false)
                (Tree.split
                  (Tree.witness (1 / 8) false)
                  (Tree.witness (-192 / 139) false)))))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 8) false)
                (Tree.split
                  (Tree.witness (1 / 8) false)
                  (Tree.witness (-64 / 47) false)))
              (Tree.witness (15679283 / 100000000) false))))))
    (Tree.witness (7 / 64) false))

private theorem cover7LLRLRRRRLLRRLLRLLLLL : Exterior false false false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (-1), (-7 / 8), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (-1), (-7 / 8), (1 / 4), (3 / 8)⟩ : Box) 0 cover7LLRLRRRRLLRRLLRLLLLLTree (by decide +kernel)

private def cover7LLRLRRRRLLRRLLRLLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1 / 4) true)
            (Tree.witness (1 / 8) false))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-49 / 192) true)
              (Tree.split
                (Tree.witness (48 / 31) false)
                (Tree.witness (-64 / 47) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-48 / 35) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (23 / 192) false)
                    (Tree.witness (96 / 61) false))
                  (Tree.witness (23 / 192) false))
                (Tree.witness (-32 / 23) false))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-48 / 35) false)))
            (Tree.witness (11 / 96) false))
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.split
      (Tree.witness (32 / 21) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (48 / 31) false)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 127) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 139) false)
                    (Tree.witness (64 / 15) true))
                  (Tree.split
                    (Tree.witness (1 / 8) false)
                    (Tree.witness (48 / 31) false))))
              (Tree.witness (48 / 11) true)))
          (Tree.witness (64 / 15) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 31) false)
                (Tree.witness (-192 / 139) false))
              (Tree.witness (192 / 125) false))
            (Tree.split
              (Tree.witness (1 / 8) false)
              (Tree.split
                (Tree.witness (96 / 23) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (23 / 192) false)
                    (Tree.witness (64 / 15) true))
                  (Tree.witness (23 / 192) false)))))
          (Tree.witness (48 / 31) false)))))

private theorem cover7LLRLRRRRLLRRLLRLLLLRL : Exterior false false false (⟨(-1 / 4), (-3 / 16), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (-1), (-7 / 8), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 4), (-3 / 16), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (-1), (-7 / 8), (3 / 8), (1 / 2)⟩ : Box) 1 cover7LLRLRRRRLLRRLLRLLLLRLTree (by decide +kernel)

private def cover7LLRLRRRRLLRRLLRLLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.split
          (Tree.witness (11 / 96) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (48 / 31) false)
                      (Tree.witness (11 / 96) false))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.witness (11 / 96) false)))
        (Tree.witness (11 / 96) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (23 / 192) false)
          (Tree.witness (48 / 11) true))
        (Tree.witness (23 / 192) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25 / 192) false)
              (Tree.witness (96 / 23) true))
            (Tree.witness (7 / 64) false))
          (Tree.split
            (Tree.witness (192 / 47) true)
            (Tree.split
              (Tree.split
                (Tree.witness (11 / 96) false)
                (Tree.split
                  (Tree.witness (192 / 47) true)
                  (Tree.witness (7 / 64) false)))
              (Tree.witness (48 / 11) true))))
        (Tree.split
          (Tree.witness (7 / 64) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (23 / 192) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (7 / 64) false)
                    (Tree.witness (192 / 47) true))
                  (Tree.witness (7 / 64) false)))
              (Tree.witness (96 / 23) true))
            (Tree.witness (7 / 64) false))))))

private theorem cover7LLRLRRRRLLRRLLRLLLLRR : Exterior false false false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (-1), (-7 / 8), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (-1), (-7 / 8), (3 / 8), (1 / 2)⟩ : Box) 1 cover7LLRLRRRRLLRRLLRLLLLRRTree (by decide +kernel)


private theorem cover7LLRLRRRRLLRRLLRLLLLR : Exterior false false false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (-1), (-7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (-1), (-7 / 8), (3 / 8), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 4), (-3 / 16), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (-1), (-7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (-1), (-7 / 8), (3 / 8), (1 / 2)⟩ : Box) 0 = (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (-1), (-7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (-1), (-7 / 8), (3 / 8), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover7LLRLRRRRLLRRLLRLLLLRL) (hr.symm ▸ cover7LLRLRRRRLLRRLLRLLLLRR)


private theorem cover7LLRLRRRRLLRRLLRLLLL : Exterior false false false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (-1), (-7 / 8), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (-1), (-7 / 8), (1 / 4), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (-1), (-7 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (-1), (-7 / 8), (1 / 4), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (-1), (-7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (-1), (-7 / 8), (1 / 4), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover7LLRLRRRRLLRRLLRLLLLL) (hr.symm ▸ cover7LLRLRRRRLLRRLLRLLLLR)

private def cover7LLRLRRRRLLRRLLRLLLRTree : Tree :=
  (Tree.split
    (Tree.witness (15679283 / 100000000) false)
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (11 / 96) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-49 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (23 / 192) false)
                  (Tree.split
                    (Tree.witness (1 / 8) false)
                    (Tree.witness (-24 / 17) false)))
                (Tree.witness (7 / 64) false))
              (Tree.witness (64 / 43) false))
            (Tree.split
              (Tree.witness (7 / 64) false)
              (Tree.witness (-1638027 / 6250000) true)))))
      (Tree.witness (7 / 64) false)))

private theorem cover7LLRLRRRRLLRRLLRLLLR : Exterior false false false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (-7 / 8), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (-7 / 8), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) 4 cover7LLRLRRRRLLRRLLRLLLRTree (by decide +kernel)


private theorem cover7LLRLRRRRLLRRLLRLLL : Exterior false false false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (-1), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (-1), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (-1), (-7 / 8), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (-1), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (-7 / 8), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (-1), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover7LLRLRRRRLLRRLLRLLLL) (hr.symm ▸ cover7LLRLRRRRLLRRLLRLLLR)

private def cover7LLRLRRRRLLRRLLRLLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-96 / 71) false)
    (Tree.split
      (Tree.witness (-48 / 35) false)
      (Tree.witness (-35 / 48) true)))

private theorem cover7LLRLRRRRLLRRLLRLLRLL : Exterior false false false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (1 / 4), (3 / 8)⟩ : Box) 0 cover7LLRLRRRRLLRRLLRLLRLLTree (by decide +kernel)

private def cover7LLRLRRRRLLRRLLRLLRLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-192 / 137) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 139) false)
          (Tree.split
            (Tree.witness (-192 / 137) false)
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 41) false)
                (Tree.witness (-48 / 35) false))
              (Tree.witness (96 / 23) true))))
        (Tree.split
          (Tree.witness (-192 / 139) false)
          (Tree.split
            (Tree.witness (-192 / 137) false)
            (Tree.split
              (Tree.witness (-24 / 17) false)
              (Tree.witness (96 / 65) false)))))
      (Tree.witness (-48 / 35) false)))

private theorem cover7LLRLRRRRLLRRLLRLLRLRL : Exterior false false false (⟨(-1 / 4), (-3 / 16), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 4), (-3 / 16), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (3 / 8), (1 / 2)⟩ : Box) 1 cover7LLRLRRRRLLRRLLRLLRLRLTree (by decide +kernel)

private def cover7LLRLRRRRLLRRLLRLLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 139) false)
          (Tree.witness (7 / 64) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-48 / 35) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 139) false)
                    (Tree.split
                      (Tree.witness (23 / 192) false)
                      (Tree.split
                        (Tree.witness (23 / 192) false)
                        (Tree.witness (-192 / 139) false))))
                  (Tree.split
                    (Tree.witness (-53 / 192) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (48 / 31) false))))
                (Tree.split
                  (Tree.witness (-24 / 17) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-192 / 139) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (11 / 96) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (11 / 96) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (7 / 64) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.witness (-53 / 192) true)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (23 / 192) false)
                            (Tree.witness (-1638027 / 6250000) true))
                          (Tree.witness (23 / 192) false))))
                    (Tree.witness (7 / 64) false)))
                (Tree.witness (7 / 64) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 137) false)
                  (Tree.split
                    (Tree.witness (-24 / 17) false)
                    (Tree.split
                      (Tree.witness (23 / 192) false)
                      (Tree.split
                        (Tree.witness (11 / 96) false)
                        (Tree.witness (-192 / 137) false)))))
                (Tree.split
                  (Tree.witness (7 / 64) false)
                  (Tree.split
                    (Tree.witness (-192 / 137) false)
                    (Tree.witness (7 / 64) false))))))))
      (Tree.split
        (Tree.witness (7 / 64) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (7 / 64) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-32 / 23) false)))
          (Tree.witness (7 / 64) false))))
    (Tree.witness (-192 / 139) false))

private theorem cover7LLRLRRRRLLRRLLRLLRLRRL : Exterior false false false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (3 / 4), (-1), (-7 / 8), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (3 / 4), (-1), (-7 / 8), (3 / 8), (1 / 2)⟩ : Box) 2 cover7LLRLRRRRLLRRLLRLLRLRRLTree (by decide +kernel)

private def cover7LLRLRRRRLLRRLLRLLRLRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-32 / 23) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-47 / 64) true)
            (Tree.witness (64 / 15) true))
          (Tree.split
            (Tree.witness (-47 / 64) true)
            (Tree.witness (96 / 23) true)))
        (Tree.witness (-139 / 192) true)))
    (Tree.split
      (Tree.witness (11 / 96) false)
      (Tree.witness (-71 / 96) true)))

private theorem cover7LLRLRRRRLLRRLLRLLRLRRRLLL : Exterior false false false (⟨(-3 / 16), (-1 / 8), (-3 / 16), (-1 / 8), (5 / 8), (11 / 16), (-1), (-15 / 16), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false false false (⟨(-3 / 16), (-1 / 8), (-3 / 16), (-1 / 8), (5 / 8), (11 / 16), (-1), (-15 / 16), (3 / 8), (7 / 16)⟩ : Box) 0 cover7LLRLRRRRLLRRLLRLLRLRRRLLLTree (by decide +kernel)

private def cover7LLRLRRRRLLRRLLRLLRLRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-24 / 17) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 23) true)
                  (Tree.witness (-32 / 23) false))
                (Tree.witness (64 / 15) true)))
            (Tree.witness (96 / 23) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 137) false)
              (Tree.split
                (Tree.witness (11 / 96) false)
                (Tree.witness (192 / 47) true)))
            (Tree.witness (48 / 31) false)))
        (Tree.witness (-192 / 137) false))
      (Tree.witness (4) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (11 / 96) false)
                (Tree.witness (96 / 23) true))
              (Tree.witness (7 / 64) false))
            (Tree.witness (4) true))
          (Tree.split
            (Tree.witness (7 / 64) false)
            (Tree.split
              (Tree.split
                (Tree.witness (11 / 96) false)
                (Tree.witness (96 / 23) true))
              (Tree.witness (7 / 64) false))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-32 / 23) false)
              (Tree.witness (-23 / 32) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 47) true)
                    (Tree.split
                      (Tree.witness (-192 / 137) false)
                      (Tree.witness (192 / 47) true)))
                  (Tree.witness (-32 / 23) false))
                (Tree.witness (192 / 47) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (11 / 96) false)
                      (Tree.witness (192 / 47) true))
                    (Tree.witness (11 / 96) false))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-137 / 192) true)
                      (Tree.split
                        (Tree.witness (-192 / 137) false)
                        (Tree.witness (-17 / 24) true)))
                    (Tree.witness (-24 / 17) false)))
                (Tree.witness (4) true))))
          (Tree.split
            (Tree.witness (11 / 96) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 45) false)
                (Tree.split
                  (Tree.witness (4) true)
                  (Tree.witness (-192 / 137) false)))
              (Tree.witness (23 / 192) false)))))
      (Tree.split
        (Tree.witness (96 / 23) true)
        (Tree.split
          (Tree.witness (192 / 47) true)
          (Tree.split
            (Tree.witness (-35 / 48) true)
            (Tree.witness (192 / 47) true))))))

private theorem cover7LLRLRRRRLLRRLLRLLRLRRRLLR : Exterior false false false (⟨(-3 / 16), (-1 / 8), (-3 / 16), (-1 / 8), (5 / 8), (11 / 16), (-1), (-15 / 16), (7 / 16), (1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(-3 / 16), (-1 / 8), (-3 / 16), (-1 / 8), (5 / 8), (11 / 16), (-1), (-15 / 16), (7 / 16), (1 / 2)⟩ : Box) 0 cover7LLRLRRRRLLRRLLRLLRLRRRLLRTree (by decide +kernel)


private theorem cover7LLRLRRRRLLRRLLRLLRLRRRLL : Exterior false false false (⟨(-3 / 16), (-1 / 8), (-3 / 16), (-1 / 8), (5 / 8), (11 / 16), (-1), (-15 / 16), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-3 / 16), (-1 / 8), (5 / 8), (11 / 16), (-1), (-15 / 16), (3 / 8), (1 / 2)⟩ : Box) 4 = (⟨(-3 / 16), (-1 / 8), (-3 / 16), (-1 / 8), (5 / 8), (11 / 16), (-1), (-15 / 16), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-3 / 16), (-1 / 8), (5 / 8), (11 / 16), (-1), (-15 / 16), (3 / 8), (1 / 2)⟩ : Box) 4 = (⟨(-3 / 16), (-1 / 8), (-3 / 16), (-1 / 8), (5 / 8), (11 / 16), (-1), (-15 / 16), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-3 / 16), (-1 / 8), (-3 / 16), (-1 / 8), (5 / 8), (11 / 16), (-1), (-15 / 16), (3 / 8), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover7LLRLRRRRLLRRLLRLLRLRRRLLL) (hr.symm ▸ cover7LLRLRRRRLLRRLLRLLRLRRRLLR)

private def cover7LLRLRRRRLLRRLLRLLRLRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (11 / 96) false)
        (Tree.split
          (Tree.witness (23 / 192) false)
          (Tree.witness (-23 / 32) true)))
      (Tree.witness (5 / 48) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 8) false)
              (Tree.witness (32 / 21) false))
            (Tree.split
              (Tree.witness (7 / 64) false)
              (Tree.split
                (Tree.witness (192 / 125) false)
                (Tree.witness (7 / 64) false))))
          (Tree.witness (-192 / 137) false))
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 47) true)
            (Tree.split
              (Tree.witness (23 / 192) false)
              (Tree.witness (192 / 47) true)))
          (Tree.witness (-96 / 67) false)))
      (Tree.split
        (Tree.witness (23 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (5 / 48) false)
              (Tree.witness (192 / 47) true))
            (Tree.witness (5 / 48) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-35 / 48) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (23 / 192) false)
                    (Tree.witness (-192 / 137) false))
                  (Tree.witness (96 / 23) true))
                (Tree.witness (-137 / 192) true)))
            (Tree.witness (7 / 64) false))))))

private theorem cover7LLRLRRRRLLRRLLRLLRLRRRLR : Exterior false false false (⟨(-3 / 16), (-1 / 8), (-3 / 16), (-1 / 8), (5 / 8), (11 / 16), (-15 / 16), (-7 / 8), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(-3 / 16), (-1 / 8), (-3 / 16), (-1 / 8), (5 / 8), (11 / 16), (-15 / 16), (-7 / 8), (3 / 8), (1 / 2)⟩ : Box) 4 cover7LLRLRRRRLLRRLLRLLRLRRRLRTree (by decide +kernel)


private theorem cover7LLRLRRRRLLRRLLRLLRLRRRL : Exterior false false false (⟨(-3 / 16), (-1 / 8), (-3 / 16), (-1 / 8), (5 / 8), (11 / 16), (-1), (-7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-3 / 16), (-1 / 8), (5 / 8), (11 / 16), (-1), (-7 / 8), (3 / 8), (1 / 2)⟩ : Box) 3 = (⟨(-3 / 16), (-1 / 8), (-3 / 16), (-1 / 8), (5 / 8), (11 / 16), (-1), (-15 / 16), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-3 / 16), (-1 / 8), (5 / 8), (11 / 16), (-1), (-7 / 8), (3 / 8), (1 / 2)⟩ : Box) 3 = (⟨(-3 / 16), (-1 / 8), (-3 / 16), (-1 / 8), (5 / 8), (11 / 16), (-15 / 16), (-7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-3 / 16), (-1 / 8), (-3 / 16), (-1 / 8), (5 / 8), (11 / 16), (-1), (-7 / 8), (3 / 8), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover7LLRLRRRRLLRRLLRLLRLRRRLL) (hr.symm ▸ cover7LLRLRRRRLLRRLLRLLRLRRRLR)

private def cover7LLRLRRRRLLRRLLRLLRLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-137 / 192) true)
      (Tree.split
        (Tree.witness (-192 / 139) false)
        (Tree.split
          (Tree.witness (-32 / 23) false)
          (Tree.witness (-139 / 192) true))))
    (Tree.witness (-24 / 17) false))

private theorem cover7LLRLRRRRLLRRLLRLLRLRRRR : Exterior false false false (⟨(-3 / 16), (-1 / 8), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-1), (-7 / 8), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(-3 / 16), (-1 / 8), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-1), (-7 / 8), (3 / 8), (1 / 2)⟩ : Box) 3 cover7LLRLRRRRLLRRLLRLLRLRRRRTree (by decide +kernel)


private theorem cover7LLRLRRRRLLRRLLRLLRLRRR : Exterior false false false (⟨(-3 / 16), (-1 / 8), (-3 / 16), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-3 / 16), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (3 / 8), (1 / 2)⟩ : Box) 2 = (⟨(-3 / 16), (-1 / 8), (-3 / 16), (-1 / 8), (5 / 8), (11 / 16), (-1), (-7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-3 / 16), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (3 / 8), (1 / 2)⟩ : Box) 2 = (⟨(-3 / 16), (-1 / 8), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-1), (-7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-3 / 16), (-1 / 8), (-3 / 16), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (3 / 8), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover7LLRLRRRRLLRRLLRLLRLRRRL) (hr.symm ▸ cover7LLRLRRRRLLRRLLRLLRLRRRR)


private theorem cover7LLRLRRRRLLRRLLRLLRLRR : Exterior false false false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (3 / 8), (1 / 2)⟩ : Box) 1 = (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (3 / 4), (-1), (-7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (3 / 8), (1 / 2)⟩ : Box) 1 = (⟨(-3 / 16), (-1 / 8), (-3 / 16), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (3 / 8), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover7LLRLRRRRLLRRLLRLLRLRRL) (hr.symm ▸ cover7LLRLRRRRLLRRLLRLLRLRRR)


private theorem cover7LLRLRRRRLLRRLLRLLRLR : Exterior false false false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (3 / 8), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 4), (-3 / 16), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (3 / 8), (1 / 2)⟩ : Box) 0 = (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (3 / 8), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover7LLRLRRRRLLRRLLRLLRLRL) (hr.symm ▸ cover7LLRLRRRRLLRRLLRLLRLRR)


private theorem cover7LLRLRRRRLLRRLLRLLRL : Exterior false false false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (1 / 4), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (1 / 4), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (1 / 4), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover7LLRLRRRRLLRRLLRLLRLL) (hr.symm ▸ cover7LLRLRRRRLLRRLLRLLRLR)

private def cover7LLRLRRRRLLRRLLRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-48 / 35) false)
      (Tree.witness (15679283 / 100000000) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-24 / 17) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-32 / 23) false)
              (Tree.split
                (Tree.witness (-24 / 17) false)
                (Tree.split
                  (Tree.witness (-64 / 45) false)
                  (Tree.split
                    (Tree.witness (64 / 43) false)
                    (Tree.witness (-192 / 137) false)))))
            (Tree.split
              (Tree.witness (23 / 192) false)
              (Tree.split
                (Tree.witness (-24 / 17) false)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (7 / 64) false)
                    (Tree.witness (-192 / 137) false))))))
          (Tree.witness (-192 / 139) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (7 / 64) false)
          (Tree.witness (-192 / 137) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (5 / 48) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (11 / 96) false)
                  (Tree.split
                    (Tree.witness (11 / 96) false)
                    (Tree.witness (-64 / 45) false)))
                (Tree.witness (19 / 192) false)))
            (Tree.witness (19 / 192) false))
          (Tree.witness (-64 / 45) false)))))

private theorem cover7LLRLRRRRLLRRLLRLLRR : Exterior false false false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) 4 cover7LLRLRRRRLLRRLLRLLRRTree (by decide +kernel)


private theorem cover7LLRLRRRRLLRRLLRLLR : Exterior false false false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover7LLRLRRRRLLRRLLRLLRL) (hr.symm ▸ cover7LLRLRRRRLLRRLLRLLRR)


private theorem cover7LLRLRRRRLLRRLLRLL : Exterior false false false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (-1), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover7LLRLRRRRLLRRLLRLLL) (hr.symm ▸ cover7LLRLRRRRLLRRLLRLLR)

private def cover7LLRLRRRRLLRRLLRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (32 / 7) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-47 / 64) true)
              (Tree.witness (192 / 43) true))
            (Tree.split
              (Tree.witness (-47 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (48 / 11) true)
                    (Tree.witness (-192 / 139) false))
                  (Tree.witness (32 / 7) true))
                (Tree.split
                  (Tree.witness (23 / 192) false)
                  (Tree.witness (-143 / 192) true))))))
        (Tree.witness (192 / 43) true))
      (Tree.split
        (Tree.split
          (Tree.witness (23 / 192) false)
          (Tree.witness (-143 / 192) true))
        (Tree.witness (-73 / 96) true)))
    (Tree.split
      (Tree.witness (48 / 11) true)
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 43) true)
          (Tree.split
            (Tree.witness (192 / 43) true)
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 15) true)
                (Tree.witness (-35 / 48) true))
              (Tree.witness (48 / 11) true))))
        (Tree.witness (192 / 41) true))))

private theorem cover7LLRLRRRRLLRRLLRLRLL : Exterior false false false (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (1 / 2), (5 / 8), (-1), (-7 / 8), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (1 / 2), (5 / 8), (-1), (-7 / 8), (1 / 4), (1 / 2)⟩ : Box) 4 cover7LLRLRRRRLLRRLLRLRLLTree (by decide +kernel)

private def cover7LLRLRRRRLLRRLLRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (11 / 96) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (23 / 192) false)
                  (Tree.split
                    (Tree.witness (1 / 8) false)
                    (Tree.split
                      (Tree.witness (-23 / 32) true)
                      (Tree.witness (23 / 192) false))))
                (Tree.witness (7 / 64) false)))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.witness (23 / 192) false))
          (Tree.split
            (Tree.witness (-35 / 48) true)
            (Tree.split
              (Tree.witness (-49 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (11 / 96) false)
                  (Tree.witness (-73 / 96) true))
                (Tree.witness (-49 / 64) true))))))
      (Tree.witness (11 / 96) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (3 / 2) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 21) false)
                (Tree.split
                  (Tree.witness (23 / 192) false)
                  (Tree.witness (48 / 11) true)))
              (Tree.witness (64 / 15) true))
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 133) false)
                (Tree.witness (5 / 48) false))
              (Tree.witness (32 / 21) false))))
        (Tree.witness (48 / 11) true))
      (Tree.split
        (Tree.split
          (Tree.witness (23 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (7 / 64) false)
              (Tree.split
                (Tree.witness (96 / 23) true)
                (Tree.witness (5 / 48) false)))
            (Tree.witness (5 / 48) false)))
        (Tree.witness (4) true))))

private theorem cover7LLRLRRRRLLRRLLRLRLR : Exterior false false false (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (1 / 2), (5 / 8), (-7 / 8), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (1 / 2), (5 / 8), (-7 / 8), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) 4 cover7LLRLRRRRLLRRLLRLRLRTree (by decide +kernel)


private theorem cover7LLRLRRRRLLRRLLRLRL : Exterior false false false (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (1 / 2), (5 / 8), (-1), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (1 / 2), (5 / 8), (-1), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (1 / 2), (5 / 8), (-1), (-7 / 8), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (1 / 2), (5 / 8), (-1), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (1 / 2), (5 / 8), (-7 / 8), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (1 / 2), (5 / 8), (-1), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover7LLRLRRRRLLRRLLRLRLL) (hr.symm ▸ cover7LLRLRRRRLLRRLLRLRLR)

private def cover7LLRLRRRRLLRRLLRLRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-137 / 192) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 15) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 137) false)
                (Tree.split
                  (Tree.witness (-24 / 17) false)
                  (Tree.witness (-139 / 192) true)))
              (Tree.witness (96 / 23) true)))
          (Tree.witness (-32 / 23) false))
        (Tree.witness (64 / 15) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-47 / 64) true)
              (Tree.witness (64 / 15) true))
            (Tree.split
              (Tree.witness (-47 / 64) true)
              (Tree.split
                (Tree.witness (192 / 47) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (96 / 23) true)
                    (Tree.witness (-35 / 48) true))
                  (Tree.witness (-143 / 192) true)))))
          (Tree.split
            (Tree.witness (-137 / 192) true)
            (Tree.split
              (Tree.witness (-145 / 192) true)
              (Tree.split
                (Tree.witness (-96 / 67) false)
                (Tree.witness (-143 / 192) true)))))
        (Tree.witness (-47 / 64) true))))

private theorem cover7LLRLRRRRLLRRLLRLRRL : Exterior false false false (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (5 / 8), (3 / 4), (-1), (-7 / 8), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (5 / 8), (3 / 4), (-1), (-7 / 8), (1 / 4), (1 / 2)⟩ : Box) 4 cover7LLRLRRRRLLRRLLRLRRLTree (by decide +kernel)

private def cover7LLRLRRRRLLRRLLRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-24 / 17) false)
      (Tree.witness (-73 / 96) true))
    (Tree.witness (-49 / 64) true))

private theorem cover7LLRLRRRRLLRRLLRLRRRL : Exterior false false false (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 4), (3 / 8)⟩ : Box) 0 cover7LLRLRRRRLLRRLLRLRRRLTree (by decide +kernel)

private def cover7LLRLRRRRLLRRLLRLRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-24 / 17) false)
            (Tree.split
              (Tree.witness (-24 / 17) false)
              (Tree.split
                (Tree.witness (96 / 23) true)
                (Tree.witness (-71 / 96) true))))
          (Tree.witness (64 / 43) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 45) false)
            (Tree.split
              (Tree.witness (7 / 64) false)
              (Tree.split
                (Tree.witness (7 / 64) false)
                (Tree.witness (-35 / 48) true))))
          (Tree.split
            (Tree.witness (3 / 2) false)
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 65) false)
                (Tree.witness (-64 / 45) false))
              (Tree.witness (96 / 65) false)))))
      (Tree.witness (-24 / 17) false))
    (Tree.split
      (Tree.split
        (Tree.witness (48 / 11) true)
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 133) false)
            (Tree.witness (-3 / 4) true))
          (Tree.witness (96 / 23) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-3 / 4) true)
          (Tree.witness (96 / 23) true))
        (Tree.split
          (Tree.witness (-3 / 4) true)
          (Tree.split
            (Tree.witness (-96 / 67) false)
            (Tree.split
              (Tree.witness (-96 / 67) false)
              (Tree.witness (-73 / 96) true)))))))

private theorem cover7LLRLRRRRLLRRLLRLRRRRL : Exterior false false false (⟨(-1 / 4), (-3 / 16), (-1 / 8), (0), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 4), (-3 / 16), (-1 / 8), (0), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (3 / 8), (1 / 2)⟩ : Box) 1 cover7LLRLRRRRLLRRLLRLRRRRLTree (by decide +kernel)

private def cover7LLRLRRRRLLRRLLRLRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-23 / 32) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 23) true)
                  (Tree.witness (7 / 64) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-64 / 45) false)
                    (Tree.witness (192 / 47) true))
                  (Tree.split
                    (Tree.witness (7 / 64) false)
                    (Tree.witness (96 / 65) false))))
              (Tree.witness (192 / 47) true))
            (Tree.split
              (Tree.witness (7 / 64) false)
              (Tree.witness (-71 / 96) true))))
        (Tree.split
          (Tree.witness (19 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (5 / 48) false)
              (Tree.split
                (Tree.witness (7 / 64) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-3 / 4) true)
                    (Tree.witness (192 / 47) true))
                  (Tree.witness (5 / 48) false))))
            (Tree.witness (3 / 32) false))))
      (Tree.split
        (Tree.split
          (Tree.witness (-145 / 192) true)
          (Tree.split
            (Tree.witness (-64 / 45) false)
            (Tree.witness (-3 / 4) true)))
        (Tree.split
          (Tree.witness (-73 / 96) true)
          (Tree.split
            (Tree.witness (-96 / 67) false)
            (Tree.witness (-143 / 192) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (4) true)
        (Tree.split
          (Tree.witness (-149 / 192) true)
          (Tree.witness (192 / 49) true)))
      (Tree.witness (-49 / 64) true)))

private theorem cover7LLRLRRRRLLRRLLRLRRRRR : Exterior false false false (⟨(-3 / 16), (-1 / 8), (-1 / 8), (0), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(-3 / 16), (-1 / 8), (-1 / 8), (0), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (3 / 8), (1 / 2)⟩ : Box) 1 cover7LLRLRRRRLLRRLLRLRRRRRTree (by decide +kernel)


private theorem cover7LLRLRRRRLLRRLLRLRRRR : Exterior false false false (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (3 / 8), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 4), (-3 / 16), (-1 / 8), (0), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (3 / 8), (1 / 2)⟩ : Box) 0 = (⟨(-3 / 16), (-1 / 8), (-1 / 8), (0), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (3 / 8), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover7LLRLRRRRLLRRLLRLRRRRL) (hr.symm ▸ cover7LLRLRRRRLLRRLLRLRRRRR)


private theorem cover7LLRLRRRRLLRRLLRLRRR : Exterior false false false (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover7LLRLRRRRLLRRLLRLRRRL) (hr.symm ▸ cover7LLRLRRRRLLRRLLRLRRRR)


private theorem cover7LLRLRRRRLLRRLLRLRR : Exterior false false false (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (5 / 8), (3 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (5 / 8), (3 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (5 / 8), (3 / 4), (-1), (-7 / 8), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (5 / 8), (3 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (5 / 8), (3 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover7LLRLRRRRLLRRLLRLRRL) (hr.symm ▸ cover7LLRLRRRRLLRRLLRLRRR)


private theorem cover7LLRLRRRRLLRRLLRLR : Exterior false false false (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (1 / 2), (5 / 8), (-1), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (5 / 8), (3 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover7LLRLRRRRLLRRLLRLRL) (hr.symm ▸ cover7LLRLRRRRLLRRLLRLRR)


private theorem cover7LLRLRRRRLLRRLLRL : Exterior false false false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover7LLRLRRRRLLRRLLRLL) (hr.symm ▸ cover7LLRLRRRRLLRRLLRLR)

private def cover7LLRLRRRRLLRRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (7 / 64) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-47 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (5 / 48) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-139 / 192) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (7 / 64) false)
                          (Tree.witness (-48 / 35) false))
                        (Tree.split
                          (Tree.split
                            (Tree.split
                              (Tree.witness (-139 / 192) true)
                              (Tree.split
                                (Tree.witness (-192 / 137) false)
                                (Tree.witness (-137 / 192) true)))
                            (Tree.witness (5 / 48) false))
                          (Tree.witness (-137 / 192) true)))
                      (Tree.witness (19 / 192) false)))
                  (Tree.witness (19 / 192) false)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-71 / 96) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (23 / 192) false)
                        (Tree.witness (-17 / 24) true))
                      (Tree.witness (-23 / 32) true)))
                  (Tree.witness (19 / 192) false))
                (Tree.witness (-139 / 192) true)))
            (Tree.witness (17 / 192) false)))
        (Tree.witness (3 / 32) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-49 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 23) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-145 / 192) true)
                    (Tree.witness (48 / 11) true))
                  (Tree.witness (5 / 48) false)))
              (Tree.witness (-47 / 64) true))
            (Tree.witness (-3 / 4) true)))
        (Tree.witness (7 / 64) false))
      (Tree.witness (-71 / 96) true)))

private theorem cover7LLRLRRRRLLRRLLRR : Exterior false false false (⟨(-1 / 8), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) 1 cover7LLRLRRRRLLRRLLRRTree (by decide +kernel)


private theorem cover7LLRLRRRRLLRRLLR : Exterior false false false (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 4), (-1 / 8), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 8), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover7LLRLRRRRLLRRLLRL) (hr.symm ▸ cover7LLRLRRRRLLRRLLRR)


private theorem cover7LLRLRRRRLLRRLL : Exterior false false false (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (0), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (0), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (0), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover7LLRLRRRRLLRRLLL) (hr.symm ▸ cover7LLRLRRRRLLRRLLR)

private def cover7LLRLRRRRLLRRLRLTree : Tree :=
  (Tree.witness (15679283 / 100000000) false)

private theorem cover7LLRLRRRRLLRRLRL : Exterior false false false (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4)⟩ : Box) 0 cover7LLRLRRRRLLRRLRLTree (by decide +kernel)

private def cover7LLRLRRRRLLRRLRRLLTree : Tree :=
  (Tree.split
    (Tree.witness (5 / 48) false)
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (11 / 96) false)
              (Tree.witness (-24 / 17) false)))
          (Tree.witness (17 / 192) false)))
      (Tree.witness (15679283 / 100000000) false)))

private theorem cover7LLRLRRRRLLRRLRRLL : Exterior false false false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2)⟩ : Box) 2 cover7LLRLRRRRLLRRLRRLLTree (by decide +kernel)

private def cover7LLRLRRRRLLRRLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (5 / 48) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (7 / 64) false)
            (Tree.split
              (Tree.split
                (Tree.witness (5 / 48) false)
                (Tree.witness (16 / 11) false))
              (Tree.witness (3 / 32) false)))
          (Tree.split
            (Tree.witness (192 / 133) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 43) false)
                  (Tree.witness (5 / 48) false))
                (Tree.witness (96 / 23) true))
              (Tree.split
                (Tree.witness (19 / 192) false)
                (Tree.witness (96 / 65) false)))))
        (Tree.witness (19 / 192) false)))
    (Tree.witness (17 / 192) false))

private theorem cover7LLRLRRRRLLRRLRRLRL : Exterior false false false (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (1 / 2), (5 / 8), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (1 / 2), (5 / 8), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2)⟩ : Box) 3 cover7LLRLRRRRLLRRLRRLRLTree (by decide +kernel)

private def cover7LLRLRRRRLLRRLRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (7 / 64) false)
          (Tree.split
            (Tree.witness (23 / 192) false)
            (Tree.witness (-149 / 192) true)))
        (Tree.witness (-145 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (7 / 64) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-16 / 11) false)
                    (Tree.witness (96 / 65) false))
                  (Tree.witness (7 / 64) false)))
              (Tree.witness (5 / 48) false))
            (Tree.witness (-96 / 67) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (23 / 192) false)
                      (Tree.witness (-64 / 45) false))
                    (Tree.witness (96 / 67) false))
                  (Tree.witness (23 / 192) false))
                (Tree.witness (16 / 11) false))
              (Tree.split
                (Tree.witness (5 / 48) false)
                (Tree.split
                  (Tree.witness (16 / 11) false)
                  (Tree.witness (5 / 48) false))))
            (Tree.split
              (Tree.witness (-96 / 65) false)
              (Tree.split
                (Tree.witness (-16 / 11) false)
                (Tree.split
                  (Tree.witness (-16 / 11) false)
                  (Tree.split
                    (Tree.witness (5 / 48) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (24 / 17) false)
                        (Tree.witness (3 / 32) false))
                      (Tree.witness (-49 / 64) true))))))))
        (Tree.split
          (Tree.witness (5 / 48) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-149 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (19 / 192) false)
                    (Tree.witness (-73 / 96) true))
                  (Tree.witness (-37 / 48) true)))
              (Tree.witness (17 / 192) false))
            (Tree.split
              (Tree.witness (-49 / 64) true)
              (Tree.witness (3 / 32) false))))))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.split
          (Tree.witness (17 / 192) false)
          (Tree.split
            (Tree.witness (3 / 32) false)
            (Tree.split
              (Tree.split
                (Tree.witness (3 / 32) false)
                (Tree.split
                  (Tree.witness (-96 / 65) false)
                  (Tree.witness (17 / 192) false)))
              (Tree.witness (1 / 12) false))))
        (Tree.witness (5 / 64) false))))

private theorem cover7LLRLRRRRLLRRLRRLRR : Exterior false false false (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (5 / 8), (3 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (5 / 8), (3 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2)⟩ : Box) 3 cover7LLRLRRRRLLRRLRRLRRTree (by decide +kernel)


private theorem cover7LLRLRRRRLLRRLRRLR : Exterior false false false (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (1 / 2), (5 / 8), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (5 / 8), (3 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover7LLRLRRRRLLRRLRRLRL) (hr.symm ▸ cover7LLRLRRRRLLRRLRRLRR)


private theorem cover7LLRLRRRRLLRRLRRL : Exterior false false false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 4), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 4), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover7LLRLRRRRLLRRLRRLL) (hr.symm ▸ cover7LLRLRRRRLLRRLRRLR)

private def cover7LLRLRRRRLLRRLRRRTree : Tree :=
  (Tree.witness (1 / 12) false)

private theorem cover7LLRLRRRRLLRRLRRR : Exterior false false false (⟨(-1 / 8), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2)⟩ : Box) 1 cover7LLRLRRRRLLRRLRRRTree (by decide +kernel)


private theorem cover7LLRLRRRRLLRRLRR : Exterior false false false (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 4), (-1 / 8), (-1 / 4), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 8), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover7LLRLRRRRLLRRLRRL) (hr.symm ▸ cover7LLRLRRRRLLRRLRRR)


private theorem cover7LLRLRRRRLLRRLR : Exterior false false false (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (0), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (0), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (0), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover7LLRLRRRRLLRRLRL) (hr.symm ▸ cover7LLRLRRRRLLRRLRR)


private theorem cover7LLRLRRRRLLRRL : Exterior false false false (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover7LLRLRRRRLLRRLL) (hr.symm ▸ cover7LLRLRRRRLLRRLR)

private def cover7LLRLRRRRLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-143 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 139) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-145 / 192) true)
                (Tree.split
                  (Tree.witness (-32 / 23) false)
                  (Tree.witness (-143 / 192) true)))
              (Tree.witness (-192 / 133) false))
            (Tree.witness (-143 / 192) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-73 / 96) true)
                (Tree.split
                  (Tree.witness (-64 / 45) false)
                  (Tree.witness (-3 / 4) true)))
              (Tree.split
                (Tree.witness (-49 / 64) true)
                (Tree.split
                  (Tree.witness (-64 / 45) false)
                  (Tree.witness (-145 / 192) true))))
            (Tree.witness (-3 / 4) true))
          (Tree.witness (-149 / 192) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (1 / 8) false)
          (Tree.witness (-25 / 32) true))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 133) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 131) false)
              (Tree.split
                (Tree.witness (5 / 48) false)
                (Tree.split
                  (Tree.witness (-16 / 11) false)
                  (Tree.witness (3 / 32) false))))
            (Tree.witness (-64 / 45) false)))
        (Tree.split
          (Tree.witness (5 / 48) false)
          (Tree.witness (-37 / 48) true)))))

private theorem cover7LLRLRRRRLLRRR : Exterior false false false (⟨(-1 / 4), (0), (-1 / 4), (0), (3 / 4), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 4), (0), (-1 / 4), (0), (3 / 4), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 3 cover7LLRLRRRRLLRRRTree (by decide +kernel)


private theorem cover7LLRLRRRRLLRR : Exterior false false false (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 4), (0), (-1 / 4), (0), (3 / 4), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover7LLRLRRRRLLRRL) (hr.symm ▸ cover7LLRLRRRRLLRRR)


private theorem cover7LLRLRRRRLLR : Exterior false false false (⟨(-1 / 4), (0), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 4), (0), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover7LLRLRRRRLLRL) (hr.symm ▸ cover7LLRLRRRRLLRR)

public theorem cover7LLRLRRRRLLR_checked : Exterior false false false (⟨(-1 / 4), (0), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := cover7LLRLRRRRLLR

end CFM.Six.PhaseCover
