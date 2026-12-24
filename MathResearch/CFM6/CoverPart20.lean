module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover1LLRRLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-19 / 32) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (96 / 31) false)
                    (Tree.witness (-115 / 192) true))
                  (Tree.split
                    (Tree.witness (192 / 59) false)
                    (Tree.witness (-1 / 48) true)))
                (Tree.split
                  (Tree.witness (-115 / 192) true)
                  (Tree.split
                    (Tree.witness (192 / 59) false)
                    (Tree.witness (-1 / 192) true))))
              (Tree.split
                (Tree.split
                  (Tree.witness (-19 / 32) true)
                  (Tree.witness (41 / 96) false))
                (Tree.witness (-7 / 12) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 59) false)
                    (Tree.split
                      (Tree.witness (-19 / 32) true)
                      (Tree.witness (-64 / 59) false)))
                  (Tree.witness (64 / 21) false))
                (Tree.witness (192 / 65) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (96 / 31) false)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.split
                    (Tree.witness (16 / 5) false)
                    (Tree.split
                      (Tree.witness (-1 / 48) true)
                      (Tree.witness (32 / 11) false))))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (192 / 67) false)))))
          (Tree.split
            (Tree.witness (-1 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-1 / 64) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1 / 32) true)))
              (Tree.split
                (Tree.witness (-1 / 64) true)
                (Tree.witness (-60607241 / 100000000) true))))))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-113 / 192) true)
            (Tree.split
              (Tree.witness (192 / 65) false)
              (Tree.witness (-115 / 192) true)))
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-7 / 12) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (3) false)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.split
                        (Tree.witness (64 / 23) false)
                        (Tree.witness (-60607241 / 100000000) true)))))
                (Tree.witness (-113 / 192) true))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover1LLRRLLLLLL : Exterior true true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 0 cover1LLRRLLLLLLTree (by decide +kernel)

private def cover1LLRRLLLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-12 / 11) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (192 / 71) false))
              (Tree.witness (-48 / 41) false))
            (Tree.witness (-192 / 163) false)))
        (Tree.witness (-192 / 169) false))
      (Tree.split
        (Tree.witness (192 / 71) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 85) false)
                (Tree.split
                  (Tree.witness (192 / 67) false)
                  (Tree.witness (-1 / 16) true)))
              (Tree.split
                (Tree.witness (-64 / 57) false)
                (Tree.split
                  (Tree.witness (32 / 11) false)
                  (Tree.witness (-7 / 192) true))))
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 57) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-3 / 64) true)
                    (Tree.witness (96 / 35) false))
                  (Tree.witness (-13 / 192) true)))
              (Tree.witness (-96 / 83) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (192 / 73) false))
              (Tree.witness (64 / 25) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (8 / 3) false)
                  (Tree.witness (-96 / 79) false)))
              (Tree.witness (-192 / 157) false))))))
    (Tree.split
      (Tree.witness (-96 / 83) false)
      (Tree.split
        (Tree.witness (64 / 23) false)
        (Tree.split
          (Tree.witness (-96 / 83) false)
          (Tree.witness (-96 / 79) false)))))

private theorem cover1LLRRLLLLLRL : Exterior true true false (⟨(-1), (-3 / 4), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true true false (⟨(-1), (-3 / 4), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 cover1LLRRLLLLLRLTree (by decide +kernel)

private def cover1LLRRLLLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-192 / 161) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 65) false)
                  (Tree.witness (-96 / 85) false))
                (Tree.witness (64 / 23) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 65) false)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (192 / 67) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (49 / 96) false)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (15 / 32) false))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (192 / 65) false)
                  (Tree.witness (-60607241 / 100000000) true)))))
          (Tree.split
            (Tree.witness (96 / 37) false)
            (Tree.split
              (Tree.witness (97 / 192) false)
              (Tree.witness (48 / 19) false))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-7 / 192) true)
                    (Tree.witness (-192 / 163) false))
                  (Tree.witness (-13 / 192) true)))
              (Tree.witness (-125 / 192) true))
            (Tree.witness (-2 / 3) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (64 / 25) false)
                  (Tree.witness (-50000000 / 38852541) false)))
              (Tree.witness (-64 / 53) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 157) false)
                    (Tree.witness (29 / 64) false))
                  (Tree.witness (-50000000 / 38852541) false)))
              (Tree.witness (-192 / 157) false))))))
    (Tree.split
      (Tree.witness (-64 / 55) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 35) false)
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (96 / 37) false))
        (Tree.witness (-64 / 53) false))))

private theorem cover1LLRRLLLLLRR : Exterior true true false (⟨(-3 / 4), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true true false (⟨(-3 / 4), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 cover1LLRRLLLLLRRTree (by decide +kernel)


private theorem cover1LLRRLLLLLR : Exterior true true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 = (⟨(-1), (-3 / 4), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 = (⟨(-3 / 4), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 (hl.symm ▸ cover1LLRRLLLLLRL) (hr.symm ▸ cover1LLRRLLLLLRR)


private theorem cover1LLRRLLLLL : Exterior true true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover1LLRRLLLLLL) (hr.symm ▸ cover1LLRRLLLLLR)

private def cover1LLRRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-1 / 64) true)
              (Tree.witness (-21 / 32) true)))
          (Tree.witness (-1 / 24) true))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-61 / 96) true)
            (Tree.witness (-7 / 192) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (-1 / 32) true))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1 / 16) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (-7 / 96) true)))
                (Tree.split
                  (Tree.witness (-13 / 192) true)
                  (Tree.witness (-65 / 96) true)))
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.split
              (Tree.witness (-5 / 64) true)
              (Tree.witness (-50000000 / 38852541) false))))
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (-64 / 53) false)
            (Tree.split
              (Tree.witness (-45 / 64) true)
              (Tree.witness (-50000000 / 38852541) false)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-65 / 96) true)
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.split
              (Tree.witness (-11 / 16) true)
              (Tree.witness (-50000000 / 38852541) false))))
        (Tree.witness (-50000000 / 38852541) false))))

private theorem cover1LLRRLLLLR : Exterior true true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) :=
  check_sound true true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) 4 cover1LLRRLLLLRTree (by decide +kernel)


private theorem cover1LLRRLLLL : Exterior true true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover1LLRRLLLLL) (hr.symm ▸ cover1LLRRLLLLR)

private def cover1LLRRLLLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1 / 96) true)
              (Tree.witness (192 / 67) false))
            (Tree.split
              (Tree.witness (-1 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-64) true)
                  (Tree.witness (-1 / 48) true))
                (Tree.witness (35 / 96) false))))
          (Tree.witness (192 / 67) false))
        (Tree.witness (-7 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-1 / 64) true)
          (Tree.witness (64 / 23) false))
        (Tree.witness (-11 / 192) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-96) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 7) true)
                  (Tree.witness (-115 / 192) true))
                (Tree.witness (-48) true))
              (Tree.witness (-32) true)))
          (Tree.witness (32 / 11) false))
        (Tree.split
          (Tree.witness (-1 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1 / 32) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1 / 48) true)))
            (Tree.split
              (Tree.witness (-1 / 32) true)
              (Tree.witness (-60607241 / 100000000) true)))))
      (Tree.split
        (Tree.witness (192) true)
        (Tree.witness (-1 / 32) true))))

private theorem cover1LLRRLLLRLLL : Exterior true true false (⟨(-1), (-3 / 4), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true true false (⟨(-1), (-3 / 4), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 1 cover1LLRRLLLRLLLTree (by decide +kernel)

private def cover1LLRRLLLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (35 / 96) false)
          (Tree.split
            (Tree.split
              (Tree.witness (85 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 21) false)
                  (Tree.split
                    (Tree.witness (-115 / 192) true)
                    (Tree.witness (192 / 67) false)))
                (Tree.witness (96 / 35) false)))
            (Tree.witness (41 / 96) false)))
        (Tree.witness (-1 / 32) true))
      (Tree.split
        (Tree.split
          (Tree.witness (31 / 96) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-7 / 192) true)
              (Tree.witness (8 / 3) false))
            (Tree.witness (11 / 32) false)))
        (Tree.witness (-5 / 96) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-115 / 192) true)
                (Tree.witness (23 / 64) false))
              (Tree.witness (-115 / 192) true))
            (Tree.witness (-115 / 192) true))
          (Tree.split
            (Tree.witness (64 / 23) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (192) true)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.witness (-39 / 64) true))
      (Tree.split
        (Tree.split
          (Tree.witness (73 / 192) false)
          (Tree.witness (32) true))
        (Tree.witness (65 / 192) false))))

private theorem cover1LLRRLLLRLLR : Exterior true true false (⟨(-3 / 4), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true true false (⟨(-3 / 4), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 1 cover1LLRRLLLRLLRTree (by decide +kernel)


private theorem cover1LLRRLLLRLL : Exterior true true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(-1), (-3 / 4), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(-3 / 4), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 0 (hl.symm ▸ cover1LLRRLLLRLLL) (hr.symm ▸ cover1LLRRLLLRLLR)

private def cover1LLRRLLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (48 / 17) false)
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 71) false)
            (Tree.split
              (Tree.witness (-13 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 67) false)
                  (Tree.witness (-7 / 96) true))
                (Tree.witness (-13 / 192) true))))
          (Tree.witness (96 / 37) false)))
      (Tree.witness (192 / 77) false))
    (Tree.witness (192 / 73) false))

private theorem cover1LLRRLLLRLRL : Exterior true true false (⟨(-1), (-3 / 4), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true true false (⟨(-1), (-3 / 4), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 cover1LLRRLLLRLRLTree (by decide +kernel)

private def cover1LLRRLLLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192 / 73) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1 / 16) true)
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 37) false)
                (Tree.witness (-7 / 96) true))
              (Tree.witness (-13 / 192) true)))
          (Tree.split
            (Tree.witness (-3 / 64) true)
            (Tree.split
              (Tree.witness (-31 / 48) true)
              (Tree.witness (-5 / 96) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 73) false)
                (Tree.split
                  (Tree.witness (-17 / 192) true)
                  (Tree.witness (192 / 77) false)))
              (Tree.witness (48 / 19) false))
            (Tree.witness (48 / 19) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (41 / 96) false)
                (Tree.split
                  (Tree.witness (-1 / 12) true)
                  (Tree.witness (27 / 64) false)))
              (Tree.witness (13 / 32) false))
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 37) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-5 / 64) true)
                      (Tree.witness (-67 / 96) true))
                    (Tree.witness (-45 / 64) true))
                  (Tree.witness (-50000000 / 38852541) false)))
              (Tree.split
                (Tree.witness (192 / 73) false)
                (Tree.split
                  (Tree.witness (-17 / 192) true)
                  (Tree.witness (192 / 77) false))))))))
    (Tree.split
      (Tree.witness (8 / 3) false)
      (Tree.split
        (Tree.witness (-5 / 64) true)
        (Tree.split
          (Tree.witness (64 / 25) false)
          (Tree.witness (27 / 64) false)))))

private theorem cover1LLRRLLLRLRRL : Exterior true true false (⟨(-3 / 4), (-1 / 2), (-1), (-3 / 4), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true true false (⟨(-3 / 4), (-1 / 2), (-1), (-3 / 4), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 cover1LLRRLLLRLRRLTree (by decide +kernel)

private def cover1LLRRLLLRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (96 / 35) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 71) false)
                (Tree.witness (-131 / 192) true))
              (Tree.split
                (Tree.witness (96 / 35) false)
                (Tree.witness (-7 / 96) true)))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (48 / 19) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (48 / 19) false)
                (Tree.witness (-131 / 192) true)))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.witness (96 / 37) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 73) false)
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.witness (48 / 19) false))
            (Tree.witness (192 / 77) false)))))
    (Tree.split
      (Tree.witness (96 / 35) false)
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 77) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 37) false)
                (Tree.witness (-1 / 12) true))
              (Tree.witness (-7 / 96) true))
            (Tree.split
              (Tree.witness (-125 / 192) true)
              (Tree.split
                (Tree.witness (192 / 73) false)
                (Tree.witness (-7 / 96) true)))))
        (Tree.witness (64 / 25) false))))

private theorem cover1LLRRLLLRLRRR : Exterior true true false (⟨(-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true true false (⟨(-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 cover1LLRRLLLRLRRRTree (by decide +kernel)


private theorem cover1LLRRLLLRLRR : Exterior true true false (⟨(-3 / 4), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-3 / 4), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 = (⟨(-3 / 4), (-1 / 2), (-1), (-3 / 4), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 4), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 = (⟨(-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-3 / 4), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 (hl.symm ▸ cover1LLRRLLLRLRRL) (hr.symm ▸ cover1LLRRLLLRLRRR)


private theorem cover1LLRRLLLRLR : Exterior true true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 = (⟨(-1), (-3 / 4), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 = (⟨(-3 / 4), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 (hl.symm ▸ cover1LLRRLLLRLRL) (hr.symm ▸ cover1LLRRLLLRLRR)


private theorem cover1LLRRLLLRL : Exterior true true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover1LLRRLLLRLL) (hr.symm ▸ cover1LLRRLLLRLR)

private def cover1LLRRLLLRRTree : Tree :=
  (Tree.split
    (Tree.witness (-7 / 192) true)
    (Tree.split
      (Tree.split
        (Tree.witness (-7 / 96) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-3 / 64) true)
              (Tree.split
                (Tree.witness (96 / 37) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (-1 / 12) true))
                  (Tree.witness (32 / 13) false))))
            (Tree.split
              (Tree.witness (-1 / 12) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-5 / 48) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (-5 / 48) true)))
                (Tree.witness (-5 / 64) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-1 / 12) true)
              (Tree.witness (64 / 25) false))
            (Tree.witness (-5 / 48) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-17 / 192) true)
              (Tree.split
                (Tree.witness (-17 / 192) true)
                (Tree.split
                  (Tree.witness (-7 / 64) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (-7 / 64) true)))))
            (Tree.witness (-7 / 64) true))
          (Tree.witness (-7 / 64) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-5 / 64) true)
                  (Tree.witness (-67 / 96) true))
                (Tree.witness (-67 / 96) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (-17 / 192) true))
                  (Tree.witness (-64 / 51) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-137 / 192) true)
                        (Tree.witness (-50000000 / 38852541) false))
                      (Tree.witness (-35 / 48) true)))
                  (Tree.witness (-50000000 / 38852541) false))))
            (Tree.split
              (Tree.witness (-1 / 12) true)
              (Tree.split
                (Tree.witness (-1 / 12) true)
                (Tree.witness (-143 / 192) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-1 / 12) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-11 / 96) true)
                  (Tree.witness (192 / 79) false))
                (Tree.split
                  (Tree.witness (-11 / 96) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 79) false)
                      (Tree.witness (-47 / 64) true))
                    (Tree.witness (-5 / 48) true)))))
            (Tree.witness (-7 / 64) true))))))

private theorem cover1LLRRLLLRR : Exterior true true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (-1), (0)⟩ : Box) :=
  check_sound true true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (-1), (0)⟩ : Box) 4 cover1LLRRLLLRRTree (by decide +kernel)


private theorem cover1LLRRLLLR : Exterior true true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover1LLRRLLLRL) (hr.symm ▸ cover1LLRRLLLRR)


private theorem cover1LLRRLLL : Exterior true true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover1LLRRLLLL) (hr.symm ▸ cover1LLRRLLLR)

private def cover1LLRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 53) false)
            (Tree.split
              (Tree.witness (192 / 71) false)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-50000000 / 38852541) false))))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (64 / 25) false))
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (64 / 25) false))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.witness (-11 / 16) true))

private theorem cover1LLRRLLRL : Exterior true true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 cover1LLRRLLRLTree (by decide +kernel)

private def cover1LLRRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-64) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (96) true))
          (Tree.witness (-64) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-96) true)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 25) false)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 7) true)
              (Tree.witness (-137 / 192) true))
            (Tree.witness (192 / 11) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (8 / 3) false)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (32 / 13) false)))
            (Tree.split
              (Tree.witness (192 / 11) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 77) false)
                  (Tree.witness (-43 / 64) true))
                (Tree.witness (48 / 19) false))))
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 3) true)
              (Tree.witness (-35 / 48) true))
            (Tree.witness (192 / 13) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-41 / 64) true)
              (Tree.witness (-7 / 192) true))
            (Tree.witness (-7 / 192) true))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (-192) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (-5 / 192) true))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-67 / 96) true)
                (Tree.witness (192 / 79) false))
              (Tree.witness (-23 / 32) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 77) false)
                  (Tree.split
                    (Tree.witness (-13 / 192) true)
                    (Tree.witness (-45 / 64) true)))
                (Tree.witness (48 / 19) false))
              (Tree.split
                (Tree.witness (-5 / 64) true)
                (Tree.witness (64 / 27) false))))
          (Tree.witness (-23 / 32) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-139 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-11 / 16) true)
                (Tree.split
                  (Tree.witness (192 / 79) false)
                  (Tree.witness (-35 / 48) true)))
              (Tree.witness (-17 / 24) true)))
          (Tree.witness (-71 / 96) true)))))

private theorem cover1LLRRLLRR : Exterior true true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) 3 cover1LLRRLLRRTree (by decide +kernel)


private theorem cover1LLRRLLR : Exterior true true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover1LLRRLLRL) (hr.symm ▸ cover1LLRRLLRR)


private theorem cover1LLRRLL : Exterior true true false (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover1LLRRLLL) (hr.symm ▸ cover1LLRRLLR)

private def cover1LLRRLRLLTree : Tree :=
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
                  (Tree.split
                    (Tree.witness (109 / 192) false)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15 / 32) false)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (25 / 48) false))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-50000000 / 38852541) false)
                      (Tree.witness (27 / 64) false))
                    (Tree.witness (-67 / 96) true))
                  (Tree.witness (-23 / 32) true)))))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (96 / 37) false))
                    (Tree.witness (-21 / 32) true))
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (91 / 192) false)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.witness (-65 / 96) true))

private theorem cover1LLRRLRLL : Exterior true true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 cover1LLRRLRLLTree (by decide +kernel)

private def cover1LLRRLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (35 / 96) false)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-113 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (21 / 64) false)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.witness (-19 / 32) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (23 / 48) false)
            (Tree.witness (27 / 64) false))
          (Tree.split
            (Tree.split
              (Tree.witness (13 / 32) false)
              (Tree.witness (7 / 16) false))
            (Tree.witness (73 / 192) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 37) false)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (96 / 37) false))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-67 / 96) true)
                    (Tree.split
                      (Tree.witness (64 / 25) false)
                      (Tree.witness (-45 / 64) true)))
                  (Tree.witness (-45 / 64) true))
                (Tree.witness (-137 / 192) true))))
          (Tree.split
            (Tree.witness (48 / 19) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (31 / 96) false)
                  (Tree.witness (-43 / 64) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.split
                (Tree.witness (96 / 41) false)
                (Tree.split
                  (Tree.witness (3 / 8) false)
                  (Tree.split
                    (Tree.witness (-139 / 192) true)
                    (Tree.witness (16 / 7) false))))))))
      (Tree.split
        (Tree.witness (79 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (48 / 19) false))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (96 / 37) false))
            (Tree.witness (-45 / 64) true))))))

private theorem cover1LLRRLRLRL : Exterior true true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (0)⟩ : Box) :=
  check_sound true true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (0)⟩ : Box) 4 cover1LLRRLRLRLTree (by decide +kernel)

private def cover1LLRRLRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (53 / 192) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-131 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-3 / 32) true)
                  (Tree.split
                    (Tree.witness (-71 / 96) true)
                    (Tree.witness (-5 / 48) true)))
                (Tree.witness (-47 / 64) true)))
            (Tree.witness (-19 / 192) true))
          (Tree.witness (-3 / 32) true))
        (Tree.split
          (Tree.witness (-23 / 32) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-131 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-5 / 48) true)
                  (Tree.witness (-23 / 32) true))
                (Tree.witness (-47 / 64) true)))
            (Tree.witness (-3 / 32) true))))
      (Tree.witness (-17 / 24) true)))

private theorem cover1LLRRLRLRR : Exterior true true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (-1), (0)⟩ : Box) :=
  check_sound true true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (-1), (0)⟩ : Box) 4 cover1LLRRLRLRRTree (by decide +kernel)


private theorem cover1LLRRLRLR : Exterior true true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover1LLRRLRLRL) (hr.symm ▸ cover1LLRRLRLRR)


private theorem cover1LLRRLRL : Exterior true true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover1LLRRLRLL) (hr.symm ▸ cover1LLRRLRLR)

private def cover1LLRRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (-60607241 / 100000000) true)
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (96 / 37) false))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.split
                (Tree.witness (48 / 19) false)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (192 / 83) false))))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (64 / 3) true)
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-2 / 3) true)))
      (Tree.witness (-131 / 192) true)))

private theorem cover1LLRRLRR : Exterior true true false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true true false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 cover1LLRRLRRTree (by decide +kernel)


private theorem cover1LLRRLR : Exterior true true false (⟨(-1 / 2), (0), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1 / 2), (0), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover1LLRRLRL) (hr.symm ▸ cover1LLRRLRR)


private theorem cover1LLRRL : Exterior true true false (⟨(-1), (0), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(-1 / 2), (0), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1), (0), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover1LLRRLL) (hr.symm ▸ cover1LLRRLR)

public theorem cover1LLRRL_checked : Exterior true true false (⟨(-1), (0), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) := cover1LLRRL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLLTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLLTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLL_checked : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLLTree : Tree :=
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
                            (Tree.witness (-1638027 / 6250000) true))))))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-1638027 / 6250000) true)))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLLTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLL_checked : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLLTree : Tree :=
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
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (65 / 128), (131 / 256), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (65 / 128), (131 / 256), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLLTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLL_checked : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (65 / 128), (131 / 256), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLRTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLR_checked : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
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
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRRLL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (65 / 128), (131 / 256), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (65 / 128), (131 / 256), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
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
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.witness (-60607241 / 100000000) true))
                        (Tree.witness (-60607241 / 100000000) true)))))
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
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
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.witness (-60607241 / 100000000) true))
                        (Tree.witness (-60607241 / 100000000) true)))
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (15679283 / 100000000) false)))))
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRRLRLL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRRLRLRTree : Tree :=
  (Tree.split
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
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-1638027 / 6250000) true))))))
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-39 / 64) true)))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (25000000 / 5300587) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRRLRLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRRLRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (33 / 128), (17 / 64)⟩ : Box) 4 = (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (33 / 128), (17 / 64)⟩ : Box) 4 = (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (33 / 128), (17 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (15679283 / 100000000) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true))))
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
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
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
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRRLRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRRLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 3 = (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 3 = (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 2 = (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (65 / 128), (131 / 256), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 2 = (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRRRTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (25000000 / 5300587) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 1 = (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 1 = (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRRR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRR_checked : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRR
private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-17 / 64) true))
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.witness (-59 / 96) true))
                        (Tree.witness (-59 / 96) true)))
                    (Tree.witness (29 / 192) false)))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (192 / 41) true))
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-59 / 96) true)))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (25000000 / 5300587) true))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.witness (-59 / 96) true)
          (Tree.witness (29 / 192) false))))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLLLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLLLRLTree : Tree :=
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
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 41) true)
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
                    (Tree.witness (-1638027 / 6250000) true)))))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-59 / 96) true)
                    (Tree.witness (-1638027 / 6250000) true))))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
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
                          (Tree.split
                            (Tree.split
                              (Tree.witness (15679283 / 100000000) false)
                              (Tree.witness (-1638027 / 6250000) true))
                            (Tree.witness (15679283 / 100000000) false))))
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true)))))
            (Tree.witness (29 / 192) false))
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.witness (192 / 41) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-17 / 64) true))))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (192 / 41) true))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (192 / 41) true)))
          (Tree.witness (192 / 41) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLLLRL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLLLRRTree : Tree :=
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
              (Tree.witness (-17 / 64) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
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
                (Tree.witness (29 / 192) false)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (192 / 41) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (15679283 / 100000000) false))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLLLRR : Exterior false true false (⟨(-43 / 256), (-21 / 128), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-43 / 256), (-21 / 128), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLLLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) 0 = (⟨(-11 / 64), (-43 / 256), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) 0 = (⟨(-43 / 256), (-21 / 128), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (9 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (9 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (9 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLLRTree : Tree :=
  (Tree.split
    (Tree.witness (15679283 / 100000000) false)
    (Tree.split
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
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.witness (29 / 192) false)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (192 / 41) true))))
            (Tree.witness (29 / 192) false))))
      (Tree.witness (15679283 / 100000000) false)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (77 / 128), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (77 / 128), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 3 = (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 3 = (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (77 / 128), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRLRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-17 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-59 / 96) true)
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-17 / 64) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.witness (-59 / 96) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.witness (-60607241 / 100000000) true))))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-59 / 96) true)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (-59 / 96) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-17 / 64) true)))
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRLRLLLL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (19 / 32), (153 / 256), (35 / 128), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (19 / 32), (153 / 256), (35 / 128), (9 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRLRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRLRLLLRTree : Tree :=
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
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-59 / 96) true))
                  (Tree.witness (-59 / 96) true))
                (Tree.witness (-59 / 96) true))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (29 / 192) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.witness (-59 / 96) true)))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-59 / 96) true)))))))
      (Tree.split
        (Tree.split
          (Tree.witness (-17 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (29 / 192) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-17 / 64) true))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRLRLLLR : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRLRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRLRLLL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-43 / 256), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) 3 = (⟨(-11 / 64), (-43 / 256), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (19 / 32), (153 / 256), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-43 / 256), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) 3 = (⟨(-11 / 64), (-43 / 256), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-43 / 256), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRLRLLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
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
              (Tree.witness (-17 / 64) true))))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-13 / 48) true)
            (Tree.witness (-60607241 / 100000000) true)))))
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
          (Tree.witness (-59 / 96) true))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.split
        (Tree.witness (-17 / 64) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-59 / 96) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRLRLLR : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-3 / 8), (-95 / 256), (135 / 256), (17 / 32), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-3 / 8), (-95 / 256), (135 / 256), (17 / 32), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRLRLL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-3 / 8), (-95 / 256), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-43 / 256), (-3 / 8), (-95 / 256), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) 2 = (⟨(-11 / 64), (-43 / 256), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-43 / 256), (-3 / 8), (-95 / 256), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) 2 = (⟨(-11 / 64), (-43 / 256), (-3 / 8), (-95 / 256), (135 / 256), (17 / 32), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-43 / 256), (-3 / 8), (-95 / 256), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRLRLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (192 / 41) true)))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-17 / 64) true)))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-13 / 48) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.witness (25000000 / 5300587) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-17 / 64) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-60607241 / 100000000) true))))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (192 / 41) true))
                  (Tree.split
                    (Tree.witness (-17 / 64) true)
                    (Tree.witness (-59 / 96) true)))))
            (Tree.witness (-59 / 96) true))
          (Tree.witness (-59 / 96) true))
        (Tree.witness (-59 / 96) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-17 / 64) true)
          (Tree.witness (192 / 41) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-17 / 64) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-17 / 64) true))))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRLRLRL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRLRLRRTree : Tree :=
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
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-59 / 96) true)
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
                (Tree.witness (-13 / 48) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-13 / 48) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (192 / 41) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.witness (-59 / 96) true))))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-59 / 96) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRLRLRR : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRLRLR : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-95 / 256), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-43 / 256), (-95 / 256), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) 2 = (⟨(-11 / 64), (-43 / 256), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-43 / 256), (-95 / 256), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) 2 = (⟨(-11 / 64), (-43 / 256), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-43 / 256), (-95 / 256), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRLRL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-43 / 256), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) 1 = (⟨(-11 / 64), (-43 / 256), (-3 / 8), (-95 / 256), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-43 / 256), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) 1 = (⟨(-11 / 64), (-43 / 256), (-95 / 256), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-43 / 256), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRLRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-39 / 64) true)
          (Tree.witness (-13 / 48) true))
        (Tree.split
          (Tree.witness (29 / 192) false)
          (Tree.witness (-13 / 48) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-13 / 48) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (-59 / 96) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.split
                  (Tree.witness (-59 / 96) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.split
                (Tree.split
                  (Tree.witness (-59 / 96) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-13 / 48) true)))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (29 / 192) false)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true)))))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRLRR : Exterior false true false (⟨(-43 / 256), (-21 / 128), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-43 / 256), (-21 / 128), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) 0 = (⟨(-11 / 64), (-43 / 256), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) 0 = (⟨(-43 / 256), (-21 / 128), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (9 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (9 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (9 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-119 / 192) true))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (17 / 64), (35 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRRRLLTree : Tree :=
  (Tree.split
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
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-17 / 64) true))
                (Tree.witness (29 / 192) false))))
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
              (Tree.split
                (Tree.split
                  (Tree.witness (-59 / 96) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.split
                (Tree.witness (-59 / 96) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-17 / 64) true))))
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
                      (Tree.witness (-59 / 96) true))
                    (Tree.witness (-59 / 96) true))))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.witness (-17 / 64) true)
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
                  (Tree.witness (-1638027 / 6250000) true)))))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (29 / 192) false)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-59 / 96) true)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-17 / 64) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRRRLL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-3 / 8), (-95 / 256), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-3 / 8), (-95 / 256), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRRRLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (29 / 192) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.witness (29 / 192) false))))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false))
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
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-1638027 / 6250000) true)))
                  (Tree.witness (-119 / 192) true))
                (Tree.witness (-59 / 96) true))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (29 / 192) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.witness (-59 / 96) true)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.witness (29 / 192) false))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRRRLRLLL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (77 / 128), (155 / 256), (35 / 128), (71 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (77 / 128), (155 / 256), (35 / 128), (71 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRRRLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRRRLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.witness (29 / 192) false))
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-17 / 64) true)
                  (Tree.witness (-59 / 96) true))
                (Tree.witness (192 / 41) true))
              (Tree.witness (-59 / 96) true))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.split
                      (Tree.witness (-119 / 192) true)
                      (Tree.witness (-1638027 / 6250000) true))))
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.witness (-59 / 96) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-17 / 64) true)
                  (Tree.witness (-119 / 192) true))
                (Tree.witness (-59 / 96) true)))
            (Tree.witness (-1638027 / 6250000) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.witness (-59 / 96) true))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (-17 / 64) true))
          (Tree.split
            (Tree.witness (-119 / 192) true)
            (Tree.witness (-17 / 64) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRRRLRLLR : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (77 / 128), (155 / 256), (71 / 256), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (77 / 128), (155 / 256), (71 / 256), (9 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRRRLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRRRLRLL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (77 / 128), (155 / 256), (35 / 128), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-43 / 256), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (77 / 128), (155 / 256), (35 / 128), (9 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-43 / 256), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (77 / 128), (155 / 256), (35 / 128), (71 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-43 / 256), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (77 / 128), (155 / 256), (35 / 128), (9 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-43 / 256), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (77 / 128), (155 / 256), (71 / 256), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-43 / 256), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (77 / 128), (155 / 256), (35 / 128), (9 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRRRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRRRLRLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRRRLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (15679283 / 100000000) false)
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (29 / 192) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (-17 / 64) true)))
                  (Tree.split
                    (Tree.witness (29 / 192) false)
                    (Tree.split
                      (Tree.witness (-59 / 96) true)
                      (Tree.witness (29 / 192) false))))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true)))))
      (Tree.witness (29 / 192) false)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRRRLRLR : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (155 / 256), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (155 / 256), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRRRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRRRLRL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-43 / 256), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 3 = (⟨(-11 / 64), (-43 / 256), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (77 / 128), (155 / 256), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-43 / 256), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 3 = (⟨(-11 / 64), (-43 / 256), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (155 / 256), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-43 / 256), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRRRLRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRRRLRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-60607241 / 100000000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-59 / 96) true))
                (Tree.witness (-59 / 96) true))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-59 / 96) true)))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-119 / 192) true)))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-119 / 192) true)
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (32 / 7) true))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-59 / 96) true))))
            (Tree.split
              (Tree.witness (-59 / 96) true)
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-59 / 96) true)))))
          (Tree.witness (-59 / 96) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-59 / 96) true))
        (Tree.witness (-59 / 96) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRRRLRRL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (77 / 128), (155 / 256), (35 / 128), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (77 / 128), (155 / 256), (35 / 128), (9 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRRRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRRRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (29 / 192) false)
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRRRLRRRL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (155 / 256), (39 / 64), (35 / 128), (71 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (155 / 256), (39 / 64), (35 / 128), (71 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRRRLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRRRLRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-59 / 96) true)))
            (Tree.witness (29 / 192) false))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (29 / 192) false)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-59 / 96) true)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.witness (-59 / 96) true))
            (Tree.witness (-119 / 192) true))
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-59 / 96) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-119 / 192) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.split
            (Tree.witness (-17 / 64) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-59 / 96) true)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (29 / 192) false)
              (Tree.witness (-59 / 96) true))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-17 / 64) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.witness (-59 / 96) true))
            (Tree.witness (-119 / 192) true)))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-59 / 96) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-119 / 192) true)))
            (Tree.witness (-59 / 96) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRRRLRRRRL : Exterior false true false (⟨(-11 / 64), (-87 / 512), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-87 / 512), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRRRLRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRRRLRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (-17 / 64) true))
        (Tree.witness (29 / 192) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-119 / 192) true))
            (Tree.witness (-119 / 192) true)))
        (Tree.witness (29 / 192) false))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRRRLRRRRR : Exterior false true false (⟨(-87 / 512), (-43 / 256), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-87 / 512), (-43 / 256), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRRRLRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRRRLRRRR : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-43 / 256), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) 0 = (⟨(-11 / 64), (-87 / 512), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-43 / 256), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) 0 = (⟨(-87 / 512), (-43 / 256), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-43 / 256), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRRRLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRRRLRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRRRLRRR : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (155 / 256), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-43 / 256), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (155 / 256), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-43 / 256), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (155 / 256), (39 / 64), (35 / 128), (71 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-43 / 256), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (155 / 256), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-43 / 256), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-43 / 256), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (155 / 256), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRRRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRRRLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRRRLRR : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-43 / 256), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 3 = (⟨(-11 / 64), (-43 / 256), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (77 / 128), (155 / 256), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-43 / 256), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 3 = (⟨(-11 / 64), (-43 / 256), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (155 / 256), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-43 / 256), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRRRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRRRLR : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-95 / 256), (-47 / 128), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-43 / 256), (-95 / 256), (-47 / 128), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 2 = (⟨(-11 / 64), (-43 / 256), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-43 / 256), (-95 / 256), (-47 / 128), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 2 = (⟨(-11 / 64), (-43 / 256), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-43 / 256), (-95 / 256), (-47 / 128), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRRRL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-43 / 256), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 1 = (⟨(-11 / 64), (-43 / 256), (-3 / 8), (-95 / 256), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-43 / 256), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 1 = (⟨(-11 / 64), (-43 / 256), (-95 / 256), (-47 / 128), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-43 / 256), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRRRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (29 / 192) false)
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (29 / 192) false)))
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
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.split
                (Tree.witness (29 / 192) false)
                (Tree.witness (-59 / 96) true)))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.witness (-59 / 96) true)
        (Tree.witness (29 / 192) false))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRRRR : Exterior false true false (⟨(-43 / 256), (-21 / 128), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-43 / 256), (-21 / 128), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRRR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 0 = (⟨(-11 / 64), (-43 / 256), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 0 = (⟨(-43 / 256), (-21 / 128), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 3 = (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 3 = (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 2 = (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 2 = (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLLR)

public theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLL_checked : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLL

end CFM.Six.PhaseCover
