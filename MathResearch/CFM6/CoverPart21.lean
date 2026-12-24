module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover1LLRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (115 / 192) false)
              (Tree.witness (-50000000 / 18699419) true))
            (Tree.split
              (Tree.witness (64 / 27) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 27) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) true)
                      (Tree.witness (12 / 5) false))
                    (Tree.witness (192 / 83) false)))
                (Tree.witness (25 / 48) false))))
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 29) false)
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (96 / 43) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (53 / 96) false)
              (Tree.witness (-192 / 145) false))
            (Tree.split
              (Tree.witness (97 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-50000000 / 38852541) false)
                      (Tree.witness (25 / 48) false))
                    (Tree.split
                      (Tree.witness (-50000000 / 38852541) false)
                      (Tree.witness (96 / 41) false)))
                  (Tree.split
                    (Tree.witness (95 / 192) false)
                    (Tree.split
                      (Tree.witness (-50000000 / 38852541) false)
                      (Tree.split
                        (Tree.witness (91 / 192) false)
                        (Tree.witness (-50000000 / 38852541) false)))))
                (Tree.witness (91 / 192) false))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (17 / 32) false))
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.split
              (Tree.witness (16 / 7) false)
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.split
                  (Tree.witness (32 / 15) false)
                  (Tree.witness (33 / 64) false)))))))
      (Tree.witness (37 / 64) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-32 / 11) true)
          (Tree.witness (-96 / 71) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (-192 / 67) true)
                  (Tree.witness (97 / 192) false)))
              (Tree.witness (-4 / 3) false)))
          (Tree.witness (-96 / 73) false)))
      (Tree.split
        (Tree.witness (-192 / 61) true)
        (Tree.split
          (Tree.witness (-16 / 5) true)
          (Tree.split
            (Tree.witness (-48 / 35) false)
            (Tree.split
              (Tree.witness (25 / 48) false)
              (Tree.witness (-96 / 67) false)))))))

private theorem cover1LLRRRLLL : Exterior true true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) 3 cover1LLRRRLLLTree (by decide +kernel)

private def cover1LLRRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (96 / 41) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (23 / 48) false)
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 27) false)
                (Tree.split
                  (Tree.witness (27 / 64) false)
                  (Tree.witness (96 / 41) false)))
              (Tree.witness (85 / 192) false)))
          (Tree.witness (192 / 85) false))
        (Tree.witness (192 / 85) false)))
    (Tree.witness (48 / 25) false))

private theorem cover1LLRRRLLRL : Exterior true true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1)⟩ : Box) :=
  check_sound true true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1)⟩ : Box) 4 cover1LLRRRLLRLTree (by decide +kernel)

private def cover1LLRRRLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 27) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 27) false)
                  (Tree.split
                    (Tree.witness (-23 / 192) true)
                    (Tree.witness (-96 / 35) true)))
                (Tree.witness (96 / 41) false))
              (Tree.witness (192 / 83) false)))
          (Tree.witness (32 / 15) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-23 / 192) true)
              (Tree.split
                (Tree.witness (-192 / 145) false)
                (Tree.witness (-1 / 8) true)))
            (Tree.split
              (Tree.witness (-1 / 8) true)
              (Tree.split
                (Tree.witness (-96 / 73) false)
                (Tree.witness (-13 / 96) true))))
          (Tree.witness (-32 / 11) true)))
      (Tree.split
        (Tree.witness (192 / 85) false)
        (Tree.split
          (Tree.witness (-7 / 48) true)
          (Tree.witness (32 / 15) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 85) false)
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 83) false)
            (Tree.witness (-4 / 3) false))
          (Tree.witness (192 / 91) false)))
      (Tree.witness (96 / 43) false)))

private theorem cover1LLRRRLLRRLL : Exterior true true false (⟨(-1), (-3 / 4), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) :=
  check_sound true true false (⟨(-1), (-3 / 4), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 1 cover1LLRRRLLRRLLTree (by decide +kernel)

private def cover1LLRRRLLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1 / 12) true)
                  (Tree.witness (15 / 32) false))
                (Tree.witness (-192 / 145) false))
              (Tree.split
                (Tree.witness (96 / 41) false)
                (Tree.witness (-13 / 96) true)))
            (Tree.split
              (Tree.witness (-96 / 73) false)
              (Tree.witness (16 / 7) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-48 / 37) false)
                  (Tree.witness (27 / 64) false))
                (Tree.witness (-96 / 73) false))
              (Tree.split
                (Tree.witness (77 / 192) false)
                (Tree.witness (-9 / 64) true)))
            (Tree.split
              (Tree.witness (-64 / 49) false)
              (Tree.split
                (Tree.witness (16 / 7) false)
                (Tree.witness (-7 / 64) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (29 / 64) false)
            (Tree.witness (192 / 91) false))
          (Tree.witness (43 / 96) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (-5 / 48) true)
          (Tree.split
            (Tree.witness (-13 / 96) true)
            (Tree.witness (-4 / 3) false)))
        (Tree.split
          (Tree.witness (-16 / 5) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 139) false)
              (Tree.split
                (Tree.witness (79 / 192) false)
                (Tree.witness (-5 / 32) true)))
            (Tree.witness (-64 / 45) false)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-19 / 192) true)
          (Tree.split
            (Tree.witness (-9 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 41) false)
                (Tree.witness (-7 / 48) true))
              (Tree.witness (-7 / 48) true))))
        (Tree.witness (48 / 23) false))
      (Tree.split
        (Tree.witness (-5 / 32) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-5 / 32) true)
            (Tree.witness (48 / 23) false))
          (Tree.split
            (Tree.witness (-31 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 31) false)
                (Tree.witness (-1 / 6) true))
              (Tree.witness (-11 / 64) true)))))))

private theorem cover1LLRRRLLRRLRL : Exterior true true false (⟨(-3 / 4), (-1 / 2), (-1), (-3 / 4), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) :=
  check_sound true true false (⟨(-3 / 4), (-1 / 2), (-1), (-3 / 4), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 2 cover1LLRRRLLRRLRLTree (by decide +kernel)

private def cover1LLRRRLLRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 85) false)
          (Tree.witness (-192 / 143) false))
        (Tree.witness (96 / 47) false))
      (Tree.witness (-32 / 23) false))
    (Tree.split
      (Tree.witness (64 / 29) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-5 / 48) true)
          (Tree.split
            (Tree.witness (-29 / 192) true)
            (Tree.split
              (Tree.witness (-4 / 3) false)
              (Tree.witness (-7 / 48) true))))
        (Tree.witness (64 / 31) false))))

private theorem cover1LLRRRLLRRLRR : Exterior true true false (⟨(-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) :=
  check_sound true true false (⟨(-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 2 cover1LLRRRLLRRLRRTree (by decide +kernel)


private theorem cover1LLRRRLLRRLR : Exterior true true false (⟨(-3 / 4), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-3 / 4), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 1 = (⟨(-3 / 4), (-1 / 2), (-1), (-3 / 4), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 4), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 1 = (⟨(-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-3 / 4), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover1LLRRRLLRRLRL) (hr.symm ▸ cover1LLRRRLLRRLRR)


private theorem cover1LLRRRLLRRL : Exterior true true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 0 = (⟨(-1), (-3 / 4), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 0 = (⟨(-3 / 4), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover1LLRRRLLRRLL) (hr.symm ▸ cover1LLRRRLLRRLR)

private def cover1LLRRRLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-16 / 5) true)
        (Tree.witness (96 / 49) false))
      (Tree.witness (64 / 33) false))
    (Tree.split
      (Tree.witness (43 / 96) false)
      (Tree.split
        (Tree.split
          (Tree.witness (23 / 48) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 19) true)
              (Tree.witness (-192 / 131) false))
            (Tree.witness (43 / 96) false)))
        (Tree.witness (48 / 25) false))))

private theorem cover1LLRRRLLRRR : Exterior true true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) :=
  check_sound true true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 0 cover1LLRRRLLRRRTree (by decide +kernel)


private theorem cover1LLRRRLLRR : Exterior true true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover1LLRRRLLRRL) (hr.symm ▸ cover1LLRRRLLRRR)


private theorem cover1LLRRRLLR : Exterior true true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover1LLRRRLLRL) (hr.symm ▸ cover1LLRRRLLRR)


private theorem cover1LLRRRLL : Exterior true true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover1LLRRRLLL) (hr.symm ▸ cover1LLRRRLLR)

private def cover1LLRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (16 / 7) false)
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.witness (192 / 83) false))
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 29) false)
                (Tree.witness (-192 / 143) false))
              (Tree.witness (192 / 85) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (37 / 64) false))
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.split
                (Tree.witness (96 / 41) false)
                (Tree.witness (-48 / 35) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (115 / 192) false))
                (Tree.witness (-23 / 32) true))
              (Tree.split
                (Tree.witness (16 / 7) false)
                (Tree.split
                  (Tree.witness (-37 / 48) true)
                  (Tree.witness (-16 / 11) false))))))
        (Tree.split
          (Tree.witness (48 / 25) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25 / 48) false)
                (Tree.split
                  (Tree.witness (-4 / 3) false)
                  (Tree.witness (101 / 192) false)))
              (Tree.witness (101 / 192) false))
            (Tree.witness (64 / 35) false))))
      (Tree.split
        (Tree.witness (-64 / 47) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 47) false)
              (Tree.witness (24 / 13) false))
            (Tree.witness (-192 / 127) false))
          (Tree.witness (-16 / 11) false))))
    (Tree.split
      (Tree.witness (32 / 15) false)
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 89) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-32 / 23) false)
              (Tree.witness (192 / 89) false))
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 91) false)
                (Tree.witness (-161 / 192) true))
              (Tree.witness (48 / 23) false))))
        (Tree.witness (32 / 17) false))))

private theorem cover1LLRRRLR : Exterior true true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 cover1LLRRRLRTree (by decide +kernel)


private theorem cover1LLRRRL : Exterior true true false (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover1LLRRRLL) (hr.symm ▸ cover1LLRRRLR)

private def cover1LLRRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (33 / 64) false)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (47 / 96) false)))
            (Tree.witness (97 / 192) false))
          (Tree.split
            (Tree.split
              (Tree.witness (55 / 96) false)
              (Tree.witness (-48 / 37) false))
            (Tree.split
              (Tree.witness (25 / 48) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 73) false)
                  (Tree.witness (-45 / 64) true))
                (Tree.witness (47 / 96) false)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (47 / 96) false)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (89 / 192) false)))
            (Tree.witness (43 / 96) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (31 / 64) false))
              (Tree.witness (-137 / 192) true))
            (Tree.split
              (Tree.witness (31 / 64) false)
              (Tree.split
                (Tree.witness (-49 / 64) true)
                (Tree.witness (29 / 64) false))))))
      (Tree.witness (23 / 48) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 73) false)
                (Tree.witness (15 / 32) false))
              (Tree.witness (-96 / 71) false)))
          (Tree.witness (-192 / 143) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-35 / 48) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-19 / 24) true)
                (Tree.witness (27 / 64) false))
              (Tree.witness (-13 / 16) true)))
          (Tree.witness (-37 / 48) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (33 / 64) false)
          (Tree.split
            (Tree.witness (-192 / 139) false)
            (Tree.split
              (Tree.witness (89 / 192) false)
              (Tree.witness (-96 / 67) false))))
        (Tree.split
          (Tree.witness (91 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (95 / 192) false)
              (Tree.witness (-64 / 45) false))
            (Tree.witness (89 / 192) false))))))

private theorem cover1LLRRRRLL : Exterior true true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) 3 cover1LLRRRRLLTree (by decide +kernel)

private def cover1LLRRRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (85 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 83) false)
            (Tree.split
              (Tree.split
                (Tree.witness (16 / 7) false)
                (Tree.split
                  (Tree.witness (5 / 12) false)
                  (Tree.split
                    (Tree.witness (-139 / 192) true)
                    (Tree.witness (192 / 83) false))))
              (Tree.witness (43 / 96) false)))
          (Tree.witness (96 / 43) false)))
      (Tree.split
        (Tree.witness (5 / 12) false)
        (Tree.split
          (Tree.split
            (Tree.witness (11 / 24) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (77 / 192) false)
                  (Tree.witness (-145 / 192) true))
                (Tree.witness (-37 / 48) true))
              (Tree.witness (79 / 192) false)))
          (Tree.witness (43 / 96) false))))
    (Tree.witness (41 / 96) false))

private theorem cover1LLRRRRLRL : Exterior true true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1)⟩ : Box) :=
  check_sound true true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1)⟩ : Box) 4 cover1LLRRRRLRLTree (by decide +kernel)

private def cover1LLRRRRLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (77 / 192) false)
              (Tree.split
                (Tree.witness (-192 / 145) false)
                (Tree.witness (77 / 192) false)))
            (Tree.witness (73 / 192) false))
          (Tree.witness (79 / 192) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-25 / 192) true)
              (Tree.witness (-192 / 143) false))
            (Tree.split
              (Tree.witness (35 / 96) false)
              (Tree.witness (-19 / 24) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (27 / 64) false)
              (Tree.witness (-24 / 17) false))
            (Tree.witness (13 / 32) false))))
      (Tree.split
        (Tree.witness (25 / 64) false)
        (Tree.split
          (Tree.witness (-29 / 192) true)
          (Tree.witness (73 / 192) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 47) false)
            (Tree.witness (-3 / 4) true))
          (Tree.split
            (Tree.split
              (Tree.witness (29 / 64) false)
              (Tree.witness (-192 / 137) false))
            (Tree.split
              (Tree.witness (13 / 32) false)
              (Tree.witness (-16 / 11) false))))
        (Tree.witness (-192 / 137) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (16 / 7) false)
                  (Tree.split
                    (Tree.witness (-25 / 192) true)
                    (Tree.witness (192 / 89) false)))
                (Tree.split
                  (Tree.witness (73 / 192) false)
                  (Tree.witness (-7 / 48) true)))
              (Tree.witness (64 / 29) false))
            (Tree.split
              (Tree.witness (23 / 64) false)
              (Tree.split
                (Tree.witness (-49 / 64) true)
                (Tree.split
                  (Tree.witness (37 / 96) false)
                  (Tree.witness (-25 / 32) true)))))
          (Tree.split
            (Tree.witness (192 / 91) false)
            (Tree.witness (79 / 192) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-7 / 48) true)
              (Tree.split
                (Tree.witness (-151 / 192) true)
                (Tree.witness (-9 / 64) true)))
            (Tree.split
              (Tree.witness (11 / 32) false)
              (Tree.witness (-77 / 96) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 67) false)
                (Tree.split
                  (Tree.witness (48 / 23) false)
                  (Tree.witness (-11 / 64) true)))
              (Tree.witness (-16 / 11) false))
            (Tree.split
              (Tree.witness (23 / 64) false)
              (Tree.split
                (Tree.witness (-24 / 17) false)
                (Tree.split
                  (Tree.witness (96 / 47) false)
                  (Tree.witness (-192 / 133) false)))))))))

private theorem cover1LLRRRRLRRLL : Exterior true true false (⟨(-1 / 2), (-1 / 4), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) :=
  check_sound true true false (⟨(-1 / 2), (-1 / 4), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 1 cover1LLRRRRLRRLLTree (by decide +kernel)

private def cover1LLRRRRLRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (77 / 192) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-77 / 96) true)
          (Tree.witness (41 / 96) false))
        (Tree.witness (-5 / 6) true))
      (Tree.split
        (Tree.witness (19 / 48) false)
        (Tree.split
          (Tree.witness (-13 / 16) true)
          (Tree.witness (23 / 64) false)))))

private theorem cover1LLRRRRLRRLR : Exterior true true false (⟨(-1 / 4), (0), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) :=
  check_sound true true false (⟨(-1 / 4), (0), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 1 cover1LLRRRRLRRLRTree (by decide +kernel)


private theorem cover1LLRRRRLRRL : Exterior true true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 2), (-1 / 4), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 4), (0), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover1LLRRRRLRRLL) (hr.symm ▸ cover1LLRRRRLRRLR)

private def cover1LLRRRRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (19 / 48) false)
      (Tree.split
        (Tree.witness (15 / 32) false)
        (Tree.witness (83 / 192) false)))
    (Tree.witness (19 / 48) false))

private theorem cover1LLRRRRLRRR : Exterior true true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) :=
  check_sound true true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 0 cover1LLRRRRLRRRTree (by decide +kernel)


private theorem cover1LLRRRRLRR : Exterior true true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1)⟩ : Box) 4 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1)⟩ : Box) 4 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover1LLRRRRLRRL) (hr.symm ▸ cover1LLRRRRLRRR)


private theorem cover1LLRRRRLR : Exterior true true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover1LLRRRRLRL) (hr.symm ▸ cover1LLRRRRLRR)


private theorem cover1LLRRRRL : Exterior true true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover1LLRRRRLL) (hr.symm ▸ cover1LLRRRRLR)

private def cover1LLRRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (13 / 24) false))
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.split
              (Tree.witness (64 / 29) false)
              (Tree.witness (-192 / 137) false)))
          (Tree.split
            (Tree.witness (-21 / 32) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-71 / 96) true)
                (Tree.witness (103 / 192) false))
              (Tree.witness (-25 / 32) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (31 / 64) false))
              (Tree.witness (-149 / 192) true)))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.witness (55 / 96) false)
        (Tree.split
          (Tree.witness (49 / 96) false)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (1 / 2) false)))))
    (Tree.split
      (Tree.witness (-73 / 96) true)
      (Tree.witness (-96 / 61) false)))

private theorem cover1LLRRRRRL : Exterior true true false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true true false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) 3 cover1LLRRRRRLTree (by decide +kernel)

private def cover1LLRRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (32 / 15) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 83) false)
              (Tree.split
                (Tree.witness (-151 / 192) true)
                (Tree.split
                  (Tree.witness (192 / 91) false)
                  (Tree.witness (-19 / 24) true))))
            (Tree.witness (96 / 43) false))
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 43) false)
              (Tree.witness (-53 / 64) true))
            (Tree.witness (24 / 11) false))))
      (Tree.split
        (Tree.witness (2) false)
        (Tree.split
          (Tree.witness (7 / 16) false)
          (Tree.witness (64 / 33) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 137) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (16 / 7) false)
                  (Tree.witness (-151 / 192) true))
                (Tree.witness (32 / 15) false))
              (Tree.split
                (Tree.witness (-77 / 96) true)
                (Tree.witness (-96 / 67) false))))
          (Tree.witness (-19 / 24) true))
        (Tree.witness (-151 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-3 / 2) false)
                (Tree.witness (83 / 192) false))
              (Tree.witness (-192 / 131) false))
            (Tree.witness (192 / 103) false))
          (Tree.split
            (Tree.witness (-192 / 125) false)
            (Tree.witness (64 / 33) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (43 / 96) false)
              (Tree.witness (-64 / 41) false))
            (Tree.split
              (Tree.witness (27 / 64) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 61) false)
                  (Tree.witness (-85 / 96) true))
                (Tree.witness (37 / 96) false))))
          (Tree.split
            (Tree.witness (-53 / 64) true)
            (Tree.split
              (Tree.witness (64 / 33) false)
              (Tree.witness (-85 / 96) true)))))))

private theorem cover1LLRRRRRR : Exterior true true false (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true true false (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) 3 cover1LLRRRRRRTree (by decide +kernel)


private theorem cover1LLRRRRR : Exterior true true false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover1LLRRRRRL) (hr.symm ▸ cover1LLRRRRRR)


private theorem cover1LLRRRR : Exterior true true false (⟨(-1 / 2), (0), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1 / 2), (0), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover1LLRRRRL) (hr.symm ▸ cover1LLRRRRR)


private theorem cover1LLRRR : Exterior true true false (⟨(-1), (0), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(-1 / 2), (0), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1), (0), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover1LLRRRL) (hr.symm ▸ cover1LLRRRR)

public theorem cover1LLRRR_checked : Exterior true true false (⟨(-1), (0), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := cover1LLRRR
private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.witness (-50000000 / 38852541) false))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) 3 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRRTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRR_checked : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) := cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRR
private def cover5LLRRRRRRRLRLLLLRTree : Tree :=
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
                        (Tree.witness (-50000000 / 18699419) true)
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (-50000000 / 18699419) true)))
                      (Tree.witness (15679283 / 100000000) false)))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.witness (-127 / 192) true))

private theorem cover5LLRRRRRRRLRLLLLR : Exterior false true false (⟨(-1 / 8), (0), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (0), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) 1 cover5LLRRRRRRRLRLLLLRTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLLR_checked : Exterior false true false (⟨(-1 / 8), (0), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) := cover5LLRRRRRRRLRLLLLR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        Tree.localLeaf
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        Tree.localLeaf
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) true))))))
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
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (73 / 128), (147 / 256), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (73 / 128), (147 / 256), (1 / 4), (33 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        Tree.localLeaf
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
                    (Tree.split
                      (Tree.witness (-50000000 / 38852541) false)
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (-50000000 / 38852541) false))
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.witness (15679283 / 100000000) false)))))
              (Tree.witness (25000000 / 5300587) true)))))
      (Tree.split
        Tree.localLeaf
        (Tree.witness (-50000000 / 38852541) false)))
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.witness (-50000000 / 38852541) false))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRLL : Exterior false true false (⟨(-47 / 256), (-93 / 512), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (1 / 4), (65 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-93 / 512), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (1 / 4), (65 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      Tree.localLeaf
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (15679283 / 100000000) false))))
          (Tree.witness (15679283 / 100000000) false))))
    (Tree.split
      Tree.localLeaf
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
                          (Tree.split
                            (Tree.witness (15679283 / 100000000) false)
                            (Tree.witness (25000000 / 5300587) true))
                          (Tree.witness (15679283 / 100000000) false))
                        (Tree.witness (-50000000 / 38852541) false))
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.witness (-50000000 / 38852541) false)))
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-50000000 / 38852541) false)))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.witness (15679283 / 100000000) false))))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRLRL : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (1 / 4), (65 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (1 / 4), (65 / 256)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (25000000 / 5300587) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.witness (25000000 / 5300587) true))))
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
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-60607241 / 100000000) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRLRR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (1 / 4), (65 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (1 / 4), (65 / 256)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRLR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (1 / 4), (65 / 256)⟩ : Box) := by
  have hl : left (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (1 / 4), (65 / 256)⟩ : Box) 1 = (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (1 / 4), (65 / 256)⟩ : Box) 1 = (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (1 / 4), (65 / 256)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (1 / 4), (65 / 256)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (1 / 4), (65 / 256)⟩ : Box) 0 = (⟨(-47 / 256), (-93 / 512), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (1 / 4), (65 / 256)⟩ : Box) 0 = (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (1 / 4), (65 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.split
          Tree.localLeaf
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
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
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-50000000 / 38852541) false)))))
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.witness (25000000 / 5300587) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRRL : Exterior false true false (⟨(-47 / 256), (-93 / 512), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-93 / 512), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRRRLLTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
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
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRRRLL : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (65 / 128), (261 / 512), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (65 / 128), (261 / 512), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRRRLRLTree : Tree :=
  (Tree.split
    Tree.localLeaf
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRRRLRL : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (261 / 512), (131 / 256), (147 / 256), (295 / 512), (65 / 256), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (261 / 512), (131 / 256), (147 / 256), (295 / 512), (65 / 256), (33 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRRRLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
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
                (Tree.witness (-192 / 149) false)))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-1638027 / 6250000) true)))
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
                  (Tree.witness (-50000000 / 38852541) false))
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (-192 / 149) false))
                (Tree.witness (-50000000 / 38852541) false))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (-1638027 / 6250000) true))))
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
          (Tree.witness (-192 / 149) false)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-192 / 149) false)))
              (Tree.witness (25000000 / 5300587) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRRRLRRLL : Exterior false true false (⟨(-93 / 512), (-185 / 1024), (-99 / 256), (-197 / 512), (261 / 512), (131 / 256), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-185 / 1024), (-99 / 256), (-197 / 512), (261 / 512), (131 / 256), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRRRLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRRRLRRLRLLTree : Tree :=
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
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRRRLRRLRLL : Exterior false true false (⟨(-185 / 1024), (-23 / 128), (-99 / 256), (-395 / 1024), (261 / 512), (523 / 1024), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-185 / 1024), (-23 / 128), (-99 / 256), (-395 / 1024), (261 / 512), (523 / 1024), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRRRLRRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRRRLRRLRLRTree : Tree :=
  (Tree.split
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
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (15679283 / 100000000) false))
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
                  (Tree.witness (15679283 / 100000000) false))))
            (Tree.witness (-192 / 149) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-50000000 / 38852541) false)))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-50000000 / 38852541) false))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.witness (15679283 / 100000000) false))
                      (Tree.witness (-50000000 / 38852541) false)))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (15679283 / 100000000) false)))))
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
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (25000000 / 5300587) true)
                            (Tree.witness (15679283 / 100000000) false))
                          (Tree.witness (25000000 / 5300587) true))
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (-1638027 / 6250000) true))))))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-1638027 / 6250000) true))))))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRRRLRRLRLR : Exterior false true false (⟨(-185 / 1024), (-23 / 128), (-99 / 256), (-395 / 1024), (523 / 1024), (131 / 256), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-185 / 1024), (-23 / 128), (-99 / 256), (-395 / 1024), (523 / 1024), (131 / 256), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRRRLRRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRRRLRRLRL : Exterior false true false (⟨(-185 / 1024), (-23 / 128), (-99 / 256), (-395 / 1024), (261 / 512), (131 / 256), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) := by
  have hl : left (⟨(-185 / 1024), (-23 / 128), (-99 / 256), (-395 / 1024), (261 / 512), (131 / 256), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) 2 = (⟨(-185 / 1024), (-23 / 128), (-99 / 256), (-395 / 1024), (261 / 512), (523 / 1024), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-185 / 1024), (-23 / 128), (-99 / 256), (-395 / 1024), (261 / 512), (131 / 256), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) 2 = (⟨(-185 / 1024), (-23 / 128), (-99 / 256), (-395 / 1024), (523 / 1024), (131 / 256), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-185 / 1024), (-23 / 128), (-99 / 256), (-395 / 1024), (261 / 512), (131 / 256), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRRRLRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRRRLRRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRRRLRRLRRLTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRRRLRRLRRL : Exterior false true false (⟨(-185 / 1024), (-23 / 128), (-395 / 1024), (-197 / 512), (261 / 512), (523 / 1024), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-185 / 1024), (-23 / 128), (-395 / 1024), (-197 / 512), (261 / 512), (523 / 1024), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRRRLRRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRRRLRRLRRRLTree : Tree :=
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
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (-50000000 / 38852541) false)))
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
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (5 / 32) false)))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (15679283 / 100000000) false)))))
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
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRRRLRRLRRRL : Exterior false true false (⟨(-185 / 1024), (-23 / 128), (-395 / 1024), (-197 / 512), (523 / 1024), (131 / 256), (295 / 512), (591 / 1024), (65 / 256), (131 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-185 / 1024), (-23 / 128), (-395 / 1024), (-197 / 512), (523 / 1024), (131 / 256), (295 / 512), (591 / 1024), (65 / 256), (131 / 512)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRRRLRRLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRRRLRRLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-50000000 / 38852541) false)))
      (Tree.witness (15679283 / 100000000) false))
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
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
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
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (25000000 / 5300587) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRRRLRRLRRRR : Exterior false true false (⟨(-185 / 1024), (-23 / 128), (-395 / 1024), (-197 / 512), (523 / 1024), (131 / 256), (591 / 1024), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-185 / 1024), (-23 / 128), (-395 / 1024), (-197 / 512), (523 / 1024), (131 / 256), (591 / 1024), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRRRLRRLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRRRLRRLRRR : Exterior false true false (⟨(-185 / 1024), (-23 / 128), (-395 / 1024), (-197 / 512), (523 / 1024), (131 / 256), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) := by
  have hl : left (⟨(-185 / 1024), (-23 / 128), (-395 / 1024), (-197 / 512), (523 / 1024), (131 / 256), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) 3 = (⟨(-185 / 1024), (-23 / 128), (-395 / 1024), (-197 / 512), (523 / 1024), (131 / 256), (295 / 512), (591 / 1024), (65 / 256), (131 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-185 / 1024), (-23 / 128), (-395 / 1024), (-197 / 512), (523 / 1024), (131 / 256), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) 3 = (⟨(-185 / 1024), (-23 / 128), (-395 / 1024), (-197 / 512), (523 / 1024), (131 / 256), (591 / 1024), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-185 / 1024), (-23 / 128), (-395 / 1024), (-197 / 512), (523 / 1024), (131 / 256), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRRRLRRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRRRLRRLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRRRLRRLRR : Exterior false true false (⟨(-185 / 1024), (-23 / 128), (-395 / 1024), (-197 / 512), (261 / 512), (131 / 256), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) := by
  have hl : left (⟨(-185 / 1024), (-23 / 128), (-395 / 1024), (-197 / 512), (261 / 512), (131 / 256), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) 2 = (⟨(-185 / 1024), (-23 / 128), (-395 / 1024), (-197 / 512), (261 / 512), (523 / 1024), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-185 / 1024), (-23 / 128), (-395 / 1024), (-197 / 512), (261 / 512), (131 / 256), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) 2 = (⟨(-185 / 1024), (-23 / 128), (-395 / 1024), (-197 / 512), (523 / 1024), (131 / 256), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-185 / 1024), (-23 / 128), (-395 / 1024), (-197 / 512), (261 / 512), (131 / 256), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRRRLRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRRRLRRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRRRLRRLR : Exterior false true false (⟨(-185 / 1024), (-23 / 128), (-99 / 256), (-197 / 512), (261 / 512), (131 / 256), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) := by
  have hl : left (⟨(-185 / 1024), (-23 / 128), (-99 / 256), (-197 / 512), (261 / 512), (131 / 256), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) 1 = (⟨(-185 / 1024), (-23 / 128), (-99 / 256), (-395 / 1024), (261 / 512), (131 / 256), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-185 / 1024), (-23 / 128), (-99 / 256), (-197 / 512), (261 / 512), (131 / 256), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) 1 = (⟨(-185 / 1024), (-23 / 128), (-395 / 1024), (-197 / 512), (261 / 512), (131 / 256), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-185 / 1024), (-23 / 128), (-99 / 256), (-197 / 512), (261 / 512), (131 / 256), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRRRLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRRRLRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRRRLRRL : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (261 / 512), (131 / 256), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) := by
  have hl : left (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (261 / 512), (131 / 256), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) 0 = (⟨(-93 / 512), (-185 / 1024), (-99 / 256), (-197 / 512), (261 / 512), (131 / 256), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (261 / 512), (131 / 256), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) 0 = (⟨(-185 / 1024), (-23 / 128), (-99 / 256), (-197 / 512), (261 / 512), (131 / 256), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (261 / 512), (131 / 256), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRRRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRRRLRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRRRLRRRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRRRLRRR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (261 / 512), (131 / 256), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (261 / 512), (131 / 256), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRRRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRRRLRR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (261 / 512), (131 / 256), (295 / 512), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (261 / 512), (131 / 256), (295 / 512), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 4 = (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (261 / 512), (131 / 256), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (261 / 512), (131 / 256), (295 / 512), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 4 = (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (261 / 512), (131 / 256), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (261 / 512), (131 / 256), (295 / 512), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRRRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRRRLR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (261 / 512), (131 / 256), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (261 / 512), (131 / 256), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 3 = (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (261 / 512), (131 / 256), (147 / 256), (295 / 512), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (261 / 512), (131 / 256), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 3 = (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (261 / 512), (131 / 256), (295 / 512), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (261 / 512), (131 / 256), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRRRL : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 2 = (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (65 / 128), (261 / 512), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 2 = (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (261 / 512), (131 / 256), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRRRRTree : Tree :=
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
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRRRR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRRR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 1 = (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 1 = (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 0 = (⟨(-47 / 256), (-93 / 512), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 0 = (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) 4 = (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) 4 = (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) 3 = (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (73 / 128), (147 / 256), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) 3 = (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRLR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRL_checked : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRRL
private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-64 / 49) false)
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRRLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (69 / 128), (35 / 64), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (69 / 128), (35 / 64), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-13 / 48) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (-64 / 49) false)))
    (Tree.split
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
                (Tree.witness (-119 / 192) true))
              (Tree.witness (-119 / 192) true))
            (Tree.witness (-119 / 192) true))
          (Tree.witness (-13 / 48) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 49) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.split
                      (Tree.witness (-13 / 48) true)
                      (Tree.witness (-119 / 192) true)))
                  (Tree.witness (-64 / 49) false))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-59 / 96) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-13 / 48) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.witness (-59 / 96) true)))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.split
              (Tree.witness (-13 / 48) true)
              (Tree.witness (-119 / 192) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRRLRL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-23 / 64), (69 / 128), (35 / 64), (39 / 64), (79 / 128), (37 / 128), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-23 / 64), (69 / 128), (35 / 64), (39 / 64), (79 / 128), (37 / 128), (19 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRRLRRTree : Tree :=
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
              (Tree.witness (-59 / 96) true))
            (Tree.witness (-119 / 192) true))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (-53 / 192) true))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-13 / 48) true)
            (Tree.witness (-59 / 96) true)))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-13 / 48) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-119 / 192) true)))))
      (Tree.witness (-119 / 192) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRRLRR : Exterior false true false (⟨(-43 / 256), (-21 / 128), (-47 / 128), (-23 / 64), (69 / 128), (35 / 64), (39 / 64), (79 / 128), (37 / 128), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-43 / 256), (-21 / 128), (-47 / 128), (-23 / 64), (69 / 128), (35 / 64), (39 / 64), (79 / 128), (37 / 128), (19 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRRLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (69 / 128), (35 / 64), (39 / 64), (79 / 128), (37 / 128), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (69 / 128), (35 / 64), (39 / 64), (79 / 128), (37 / 128), (19 / 64)⟩ : Box) 0 = (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-23 / 64), (69 / 128), (35 / 64), (39 / 64), (79 / 128), (37 / 128), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (69 / 128), (35 / 64), (39 / 64), (79 / 128), (37 / 128), (19 / 64)⟩ : Box) 0 = (⟨(-43 / 256), (-21 / 128), (-47 / 128), (-23 / 64), (69 / 128), (35 / 64), (39 / 64), (79 / 128), (37 / 128), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (69 / 128), (35 / 64), (39 / 64), (79 / 128), (37 / 128), (19 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (69 / 128), (35 / 64), (39 / 64), (79 / 128), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (69 / 128), (35 / 64), (39 / 64), (79 / 128), (9 / 32), (19 / 64)⟩ : Box) 4 = (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (69 / 128), (35 / 64), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (69 / 128), (35 / 64), (39 / 64), (79 / 128), (9 / 32), (19 / 64)⟩ : Box) 4 = (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (69 / 128), (35 / 64), (39 / 64), (79 / 128), (37 / 128), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (69 / 128), (35 / 64), (39 / 64), (79 / 128), (9 / 32), (19 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-48 / 37) false)
    (Tree.witness (-119 / 192) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRRRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (69 / 128), (35 / 64), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (69 / 128), (35 / 64), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-13 / 48) true)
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
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-119 / 192) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-119 / 192) true))
              (Tree.witness (-119 / 192) true)))
          (Tree.witness (-13 / 48) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.split
              (Tree.witness (-64 / 49) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.split
                      (Tree.witness (-13 / 48) true)
                      (Tree.witness (-119 / 192) true)))
                  (Tree.witness (-64 / 49) false))
                (Tree.witness (-5 / 8) true))))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.witness (-64 / 49) false)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRRRRL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-23 / 64), (69 / 128), (35 / 64), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-23 / 64), (69 / 128), (35 / 64), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-119 / 192) true)))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-119 / 192) true)))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-17 / 64) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-119 / 192) true)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-119 / 192) true)
          (Tree.split
            (Tree.witness (-13 / 48) true)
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
                  (Tree.witness (-119 / 192) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-5 / 8) true))
              (Tree.witness (-5 / 8) true))
            (Tree.witness (-5 / 8) true))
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
              (Tree.witness (-13 / 48) true)
              (Tree.witness (-119 / 192) true))
            (Tree.witness (-119 / 192) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRRRRR : Exterior false true false (⟨(-43 / 256), (-21 / 128), (-47 / 128), (-23 / 64), (69 / 128), (35 / 64), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-43 / 256), (-21 / 128), (-47 / 128), (-23 / 64), (69 / 128), (35 / 64), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRRRR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (69 / 128), (35 / 64), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (69 / 128), (35 / 64), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) 0 = (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-23 / 64), (69 / 128), (35 / 64), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (69 / 128), (35 / 64), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) 0 = (⟨(-43 / 256), (-21 / 128), (-47 / 128), (-23 / 64), (69 / 128), (35 / 64), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (69 / 128), (35 / 64), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRRR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (69 / 128), (35 / 64), (79 / 128), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (69 / 128), (35 / 64), (79 / 128), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 4 = (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (69 / 128), (35 / 64), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (69 / 128), (35 / 64), (79 / 128), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 4 = (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (69 / 128), (35 / 64), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (69 / 128), (35 / 64), (79 / 128), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (69 / 128), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (69 / 128), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 3 = (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (69 / 128), (35 / 64), (39 / 64), (79 / 128), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (69 / 128), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 3 = (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (69 / 128), (35 / 64), (79 / 128), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (69 / 128), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRRR)

public theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRR_checked : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (69 / 128), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRR
private def cover5LLRRRRRRRLRLLLRRRLRRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-7 / 24) true)
    (Tree.witness (-55 / 192) true))

private theorem cover5LLRRRRRRRLRLLLRRRLRRLLL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRRRLRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRRRLRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-31 / 96) true)
        (Tree.split
          (Tree.witness (-19 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-31 / 96) true)
                  (Tree.split
                    (Tree.witness (-59 / 192) true)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.split
                  (Tree.witness (-31 / 96) true)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-17 / 48) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-5 / 16) true)
                  (Tree.split
                    (Tree.witness (-7 / 24) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-61 / 192) true)))))
                (Tree.split
                  (Tree.witness (-59 / 192) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-61 / 192) true)))
                    (Tree.witness (-60607241 / 100000000) true))))
              (Tree.witness (-65 / 192) true)))))
      (Tree.split
        (Tree.witness (-5 / 16) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-31 / 96) true)
                  (Tree.split
                    (Tree.witness (-59 / 192) true)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.split
                  (Tree.witness (-61 / 192) true)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-67 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-5 / 16) true)
                  (Tree.split
                    (Tree.witness (-19 / 64) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-61 / 192) true)))))
                (Tree.witness (25 / 192) false))
              (Tree.witness (-1 / 3) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-17 / 48) true))
            (Tree.split
              (Tree.witness (-121 / 192) true)
              (Tree.witness (-1 / 3) true))))))
    (Tree.witness (-23 / 64) true))

private theorem cover5LLRRRRRRRLRLLLRRRLRRLLRL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (3 / 8), (1 / 2)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRRRLRRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRRRLRRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-59 / 192) true)
        (Tree.split
          (Tree.witness (-55 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-29 / 96) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-19 / 64) true)
                          (Tree.witness (-31 / 48) true))
                        (Tree.witness (-61 / 192) true))
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-7 / 24) true)
                          (Tree.split
                            (Tree.witness (-29 / 96) true)
                            (Tree.witness (-21 / 32) true)))
                        (Tree.witness (-5 / 16) true)))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-5 / 16) true))
                      (Tree.split
                        (Tree.witness (-125 / 192) true)
                        (Tree.witness (-59 / 192) true)))))
                (Tree.split
                  (Tree.witness (-19 / 64) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-5 / 16) true))
                      (Tree.split
                        (Tree.witness (-21 / 32) true)
                        (Tree.witness (-5 / 16) true)))
                    (Tree.witness (-125 / 192) true))))
              (Tree.witness (-21 / 64) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-19 / 64) true)
                  (Tree.split
                    (Tree.witness (-55 / 192) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-31 / 48) true)
                        (Tree.witness (-59 / 192) true))
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-7 / 24) true)
                            (Tree.witness (-21 / 32) true))
                          (Tree.witness (-127 / 192) true))
                        (Tree.witness (-29 / 96) true)))))
                (Tree.split
                  (Tree.witness (-7 / 24) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-125 / 192) true)
                        (Tree.witness (-59 / 192) true))
                      (Tree.witness (23 / 192) false))
                    (Tree.split
                      (Tree.witness (-41 / 64) true)
                      (Tree.witness (25 / 192) false)))))
              (Tree.witness (-61 / 192) true)))))
      (Tree.split
        (Tree.witness (-19 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 8) false)
              (Tree.witness (-31 / 96) true))
            (Tree.witness (25 / 192) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-19 / 64) true)
                    (Tree.witness (-125 / 192) true))
                  (Tree.witness (-21 / 32) true))
                (Tree.witness (-21 / 32) true))
              (Tree.witness (-61 / 192) true))
            (Tree.split
              (Tree.witness (23 / 192) false)
              (Tree.witness (-5 / 16) true))))))
    (Tree.witness (-11 / 32) true))

private theorem cover5LLRRRRRRRLRLLLRRRLRRLLRR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRRRLRRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRRRLRRLLR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRRRLRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRRRLRRLLRR)


private theorem cover5LLRRRRRRRLRLLLRRRLRRLL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRRRLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRRRLRRLLR)

private def cover5LLRRRRRRRLRLLLRRRLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 43) true)
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 43) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 43) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (32 / 7) true)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-125 / 192) true)))
                (Tree.witness (-31 / 96) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25 / 192) false)
                      (Tree.split
                        (Tree.witness (48 / 11) true)
                        (Tree.witness (1 / 8) false)))
                    (Tree.witness (32 / 7) true))
                  (Tree.witness (23 / 192) false))
                (Tree.witness (-59 / 192) true))))
          (Tree.witness (32 / 7) true)))
      (Tree.witness (-31 / 96) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.split
                (Tree.witness (1 / 8) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-7 / 24) true)
                    (Tree.witness (32 / 7) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-7 / 24) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (1 / 8) false)
                          (Tree.witness (-5 / 16) true))
                        (Tree.witness (1 / 8) false)))
                    (Tree.witness (192 / 43) true)))
                (Tree.witness (-5 / 16) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-7 / 24) true)
                    (Tree.witness (48 / 11) true))
                  (Tree.witness (23 / 192) false))
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.witness (192 / 43) true))
        (Tree.split
          (Tree.split
            (Tree.witness (25 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (23 / 192) false)
                (Tree.witness (-19 / 64) true))
              (Tree.witness (23 / 192) false)))
          (Tree.split
            (Tree.witness (192 / 43) true)
            (Tree.split
              (Tree.witness (192 / 43) true)
              (Tree.split
                (Tree.witness (11 / 96) false)
                (Tree.witness (48 / 11) true))))))
      (Tree.witness (-19 / 64) true)))

private theorem cover5LLRRRRRRRLRLLLRRRLRRLRL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRRRLRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRRRLRRLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 43) true)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 43) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-21 / 64) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 11) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-41 / 64) true)
                    (Tree.witness (-61 / 192) true))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-7 / 24) true)
                        (Tree.witness (-125 / 192) true))
                      (Tree.witness (-125 / 192) true))
                    (Tree.witness (-5 / 16) true))))
              (Tree.witness (192 / 43) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (48 / 11) true)
                  (Tree.split
                    (Tree.witness (-61 / 96) true)
                    (Tree.witness (-5 / 16) true)))
                (Tree.split
                  (Tree.witness (-61 / 96) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-59 / 192) true))))
              (Tree.split
                (Tree.witness (192 / 43) true)
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-5 / 16) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (-31 / 96) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-121 / 192) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-29 / 96) true)))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-21 / 64) true)
              (Tree.witness (64 / 15) true))
            (Tree.split
              (Tree.witness (-31 / 96) true)
              (Tree.split
                (Tree.witness (48 / 11) true)
                (Tree.witness (-60607241 / 100000000) true)))))))
    (Tree.split
      (Tree.witness (32 / 7) true)
      (Tree.split
        (Tree.witness (-119 / 192) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (192 / 43) true)))))

private theorem cover5LLRRRRRRRLRLLLRRRLRRLRRLLL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (3 / 8), (7 / 16)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRRRLRRLRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRRRLRRLRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (-61 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-41 / 64) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-29 / 96) true)))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-21 / 64) true)
              (Tree.witness (48 / 11) true))
            (Tree.split
              (Tree.witness (-31 / 96) true)
              (Tree.split
                (Tree.witness (48 / 11) true)
                (Tree.witness (-60607241 / 100000000) true))))))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-61 / 192) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-61 / 96) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (192 / 43) true)))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRRRLRRLRRLLR : Exterior false true false (⟨(-3 / 32), (-1 / 16), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 32), (-1 / 16), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (3 / 8), (7 / 16)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRRRLRRLRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRRRLRRLRRLL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (3 / 8), (7 / 16)⟩ : Box) 0 = (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (3 / 8), (7 / 16)⟩ : Box) 0 = (⟨(-3 / 32), (-1 / 16), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (3 / 8), (7 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRRRLRRLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRRRLRRLRRLLR)

private def cover5LLRRRRRRRLRLLLRRRLRRLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-67 / 192) true)
      (Tree.witness (192 / 43) true))
    (Tree.split
      (Tree.witness (-67 / 192) true)
      (Tree.witness (64 / 15) true)))

private theorem cover5LLRRRRRRRLRLLLRRRLRRLRRLR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (7 / 16), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (7 / 16), (1 / 2)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRRRLRRLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRRRLRRLRRL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (3 / 8), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (3 / 8), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (3 / 8), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRRRLRRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRRRLRRLRRLR)

private def cover5LLRRRRRRRLRLLLRRRLRRLRRRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-19 / 64) true)
                  (Tree.witness (192 / 43) true))
                (Tree.split
                  (Tree.witness (-19 / 64) true)
                  (Tree.witness (192 / 43) true)))
              (Tree.witness (-5 / 16) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-9 / 32) true)
                (Tree.witness (25 / 192) false))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-7 / 24) true)
                  (Tree.witness (-31 / 48) true))
                (Tree.witness (-31 / 48) true))
              (Tree.witness (-59 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-55 / 192) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-41 / 64) true)
                      (Tree.split
                        (Tree.witness (-127 / 192) true)
                        (Tree.witness (-19 / 64) true)))
                    (Tree.witness (-21 / 32) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-7 / 24) true)
                    (Tree.witness (-21 / 32) true))
                  (Tree.witness (-21 / 32) true)))
              (Tree.witness (-29 / 96) true))))
        (Tree.split
          (Tree.witness (192 / 43) true)
          (Tree.split
            (Tree.witness (48 / 11) true)
            (Tree.split
              (Tree.witness (-21 / 32) true)
              (Tree.witness (48 / 11) true)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25 / 192) false)
              (Tree.witness (-59 / 192) true))
            (Tree.witness (13 / 96) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-19 / 64) true))
            (Tree.split
              (Tree.witness (-127 / 192) true)
              (Tree.witness (-19 / 64) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (48 / 11) true)
            (Tree.split
              (Tree.witness (-127 / 192) true)
              (Tree.witness (48 / 11) true)))
          (Tree.witness (-21 / 32) true))))
    (Tree.witness (-29 / 96) true))

private theorem cover5LLRRRRRRRLRLLLRRRLRRLRRRLLLLL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (3 / 8), (7 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRRRLRRLRRRLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRRRLRRLRRRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25 / 192) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-53 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-55 / 192) true)
                  (Tree.split
                    (Tree.witness (13 / 96) false)
                    (Tree.witness (-125 / 192) true)))
                (Tree.witness (1 / 8) false))
              (Tree.witness (-29 / 96) true))
            (Tree.split
              (Tree.witness (1 / 8) false)
              (Tree.witness (-19 / 64) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (13 / 96) false)
              (Tree.witness (48 / 11) true))
            (Tree.split
              (Tree.witness (1 / 8) false)
              (Tree.witness (64 / 15) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-125 / 192) true)
              (Tree.split
                (Tree.witness (64 / 15) true)
                (Tree.split
                  (Tree.witness (-55 / 192) true)
                  (Tree.witness (48 / 11) true))))
            (Tree.split
              (Tree.witness (25 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-7 / 24) true)
                  (Tree.witness (48 / 11) true))
                (Tree.witness (25 / 192) false))))))
      (Tree.split
        (Tree.witness (1 / 8) false)
        (Tree.split
          (Tree.witness (1 / 8) false)
          (Tree.split
            (Tree.witness (-125 / 192) true)
            (Tree.witness (23 / 192) false)))))
    (Tree.witness (-19 / 64) true))

private theorem cover5LLRRRRRRRLRLLLRRRLRRLRRRLLLLR : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRRRLRRLRRRLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRRRLRRLRRRLLLL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) 3 = (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) 3 = (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRRRLRRLRRRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRRRLRRLRRRLLLLR)

private def cover5LLRRRRRRRLRLLLRRRLRRLRRRLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-19 / 64) true))
            (Tree.split
              (Tree.witness (-21 / 32) true)
              (Tree.witness (-7 / 24) true)))
          (Tree.witness (-31 / 48) true))
        (Tree.witness (-125 / 192) true))
      (Tree.witness (-125 / 192) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-61 / 192) true)
        (Tree.split
          (Tree.witness (-29 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-31 / 48) true)
              (Tree.witness (-21 / 64) true))
            (Tree.split
              (Tree.witness (-61 / 96) true)
              (Tree.witness (-31 / 96) true)))))
      (Tree.split
        (Tree.witness (-5 / 16) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-125 / 192) true)
              (Tree.witness (-21 / 64) true))
            (Tree.split
              (Tree.witness (-31 / 48) true)
              (Tree.witness (-31 / 96) true)))
          (Tree.split
            (Tree.witness (-31 / 48) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-61 / 192) true)))))))

private theorem cover5LLRRRRRRRLRLLLRRRLRRLRRRLLLRL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (11 / 16), (23 / 32), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (11 / 16), (23 / 32), (3 / 8), (7 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRRRLRRLRRRLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRRRLRRLRRRLLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-125 / 192) true)
            (Tree.witness (-7 / 24) true))
          (Tree.split
            (Tree.witness (13 / 96) false)
            (Tree.witness (-7 / 24) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-19 / 64) true)
                (Tree.witness (-21 / 32) true))
              (Tree.witness (-21 / 32) true)))
          (Tree.split
            (Tree.witness (-2 / 3) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-19 / 64) true)
                (Tree.witness (-125 / 192) true))
              (Tree.witness (-21 / 32) true)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-31 / 48) true)
                    (Tree.split
                      (Tree.witness (-127 / 192) true)
                      (Tree.witness (-29 / 96) true)))
                  (Tree.witness (-21 / 32) true))
                (Tree.witness (-127 / 192) true))
              (Tree.witness (-127 / 192) true)))
          (Tree.split
            (Tree.witness (-43 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-127 / 192) true)
                      (Tree.witness (-29 / 96) true))
                    (Tree.witness (-55 / 192) true))
                  (Tree.witness (-21 / 32) true))
                (Tree.witness (-21 / 32) true))
              (Tree.witness (-21 / 32) true))))
        (Tree.witness (-2 / 3) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-31 / 48) true)
          (Tree.witness (1 / 8) false))
        (Tree.witness (-2 / 3) true))
      (Tree.witness (-43 / 64) true)))

private theorem cover5LLRRRRRRRLRLLLRRRLRRLRRRLLLRRL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRRRLRRLRRRLLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRRRLRRLRRRLLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-59 / 192) true)
      (Tree.split
        (Tree.witness (-19 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-29 / 96) true)
                (Tree.witness (-125 / 192) true))
              (Tree.witness (-21 / 32) true))
            (Tree.witness (-61 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-29 / 96) true)
                (Tree.split
                  (Tree.witness (-7 / 24) true)
                  (Tree.witness (-127 / 192) true)))
              (Tree.witness (-31 / 48) true))
            (Tree.witness (-5 / 16) true)))))
    (Tree.split
      (Tree.witness (-29 / 96) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-59 / 192) true)
                (Tree.witness (-127 / 192) true))
              (Tree.witness (-127 / 192) true))
            (Tree.witness (-61 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-29 / 96) true)
                (Tree.witness (-21 / 32) true))
              (Tree.witness (-21 / 32) true))
            (Tree.witness (-5 / 16) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-2 / 3) true)
            (Tree.witness (-5 / 16) true))
          (Tree.split
            (Tree.witness (-2 / 3) true)
            (Tree.witness (-59 / 192) true))))))

private theorem cover5LLRRRRRRRLRLLLRRRLRRLRRRLLLRRR : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (13 / 32), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (13 / 32), (7 / 16)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRRRLRRLRRRLLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRRRLRRLRRRLLLRR : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) 4 = (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) 4 = (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (13 / 32), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRRRLRRLRRRLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRRRLRRLRRRLLLRRR)


private theorem cover5LLRRRRRRRLRLLLRRRLRRLRRRLLLR : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) 3 = (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (11 / 16), (23 / 32), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) 3 = (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRRRLRRLRRRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRRRLRRLRRRLLLRR)


private theorem cover5LLRRRRRRRLRLLLRRRLRRLRRRLLL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) 2 = (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) 2 = (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRRRLRRLRRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRRRLRRLRRRLLLR)

private def cover5LLRRRRRRRLRLLLRRRLRRLRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (48 / 11) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 43) true)
              (Tree.split
                (Tree.witness (192 / 43) true)
                (Tree.split
                  (Tree.witness (-43 / 64) true)
                  (Tree.witness (48 / 11) true))))
            (Tree.witness (32 / 7) true))
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 8) false)
              (Tree.witness (-43 / 64) true))
            (Tree.witness (-65 / 96) true)))
        (Tree.witness (48 / 11) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (48 / 11) true)
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 11) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.split
        (Tree.witness (-2 / 3) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 15) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-2 / 3) true)
                  (Tree.witness (48 / 11) true))
                (Tree.split
                  (Tree.witness (-127 / 192) true)
                  (Tree.witness (96 / 23) true))))
            (Tree.witness (48 / 11) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 15) true)
                (Tree.split
                  (Tree.witness (-2 / 3) true)
                  (Tree.witness (64 / 15) true)))
              (Tree.witness (-127 / 192) true))
            (Tree.witness (-2 / 3) true))))))

private theorem cover5LLRRRRRRRLRLLLRRRLRRLRRRLLR : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRRRLRRLRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRRRLRRLRRRLL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) 1 = (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) 1 = (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRRRLRRLRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRRRLRRLRRRLLR)

private def cover5LLRRRRRRRLRLLLRRRLRRLRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25 / 192) false)
              (Tree.witness (-127 / 192) true))
            (Tree.witness (-127 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-61 / 192) true)
              (Tree.split
                (Tree.witness (-29 / 96) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-21 / 32) true)
                    (Tree.witness (-21 / 64) true))
                  (Tree.split
                    (Tree.witness (-21 / 32) true)
                    (Tree.witness (-31 / 96) true)))))
            (Tree.split
              (Tree.witness (-59 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-127 / 192) true)
                    (Tree.witness (-31 / 96) true))
                  (Tree.witness (11 / 96) false))
                (Tree.witness (-125 / 192) true)))))
        (Tree.split
          (Tree.witness (11 / 96) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-59 / 192) true)
              (Tree.split
                (Tree.witness (-19 / 64) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (23 / 192) false)
                    (Tree.witness (-61 / 192) true))
                  (Tree.witness (23 / 192) false))))
            (Tree.witness (11 / 96) false))))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-29 / 96) true)
              (Tree.witness (-31 / 48) true))
            (Tree.witness (-125 / 192) true)))
        (Tree.split
          (Tree.witness (-43 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-7 / 24) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-43 / 64) true)
                    (Tree.witness (-5 / 16) true))
                  (Tree.split
                    (Tree.witness (-43 / 64) true)
                    (Tree.witness (-59 / 192) true)))
                (Tree.witness (-2 / 3) true)))
            (Tree.split
              (Tree.witness (1 / 8) false)
              (Tree.witness (-43 / 64) true))))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (48 / 11) true)
            (Tree.witness (-21 / 32) true)))
        (Tree.split
          (Tree.witness (-65 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 11) true)
                (Tree.split
                  (Tree.witness (64 / 15) true)
                  (Tree.witness (1 / 8) false)))
              (Tree.witness (192 / 43) true))
            (Tree.witness (23 / 192) false))))
      (Tree.witness (-2 / 3) true)))

private theorem cover5LLRRRRRRRLRLLLRRRLRRLRRRLR : Exterior false true false (⟨(-3 / 32), (-1 / 16), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 32), (-1 / 16), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRRRLRRLRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRRRLRRLRRRL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) 0 = (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) 0 = (⟨(-3 / 32), (-1 / 16), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRRRLRRLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRRRLRRLRRRLR)

private def cover5LLRRRRRRRLRLLLRRRLRRLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-21 / 64) true)
      (Tree.split
        (Tree.witness (-29 / 96) true)
        (Tree.split
          (Tree.witness (48 / 11) true)
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 15) true)
              (Tree.split
                (Tree.witness (-5 / 16) true)
                (Tree.witness (48 / 11) true)))
            (Tree.witness (-65 / 192) true)))))
    (Tree.split
      (Tree.witness (-31 / 96) true)
      (Tree.split
        (Tree.witness (96 / 23) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 15) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-61 / 192) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (-67 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-59 / 192) true)
                (Tree.witness (64 / 15) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-59 / 192) true)
                  (Tree.witness (-127 / 192) true))
                (Tree.witness (-2 / 3) true)))
            (Tree.witness (-1 / 3) true))))))

private theorem cover5LLRRRRRRRLRLLLRRRLRRLRRRR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (7 / 16), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (7 / 16), (1 / 2)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRRRLRRLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRRRLRRLRRR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRRRLRRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRRRLRRLRRRR)


private theorem cover5LLRRRRRRRLRLLLRRRLRRLRR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRRRLRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRRRLRRLRRR)


private theorem cover5LLRRRRRRRLRLLLRRRLRRLR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRRRLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRRRLRRLRR)


private theorem cover5LLRRRRRRRLRLLLRRRLRRL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRRRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRRRLRRLR)

private def cover5LLRRRRRRRLRLLLRRRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-5 / 16) true)
            (Tree.split
              (Tree.witness (1 / 8) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (11 / 96) false)
                  (Tree.witness (-65 / 192) true))
                (Tree.witness (11 / 96) false))))
          (Tree.witness (5 / 48) false))
        (Tree.witness (-11 / 32) true))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-21 / 64) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-29 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-35 / 96) true))
                (Tree.split
                  (Tree.witness (-61 / 96) true)
                  (Tree.witness (-67 / 192) true))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-11 / 32) true))
                (Tree.split
                  (Tree.witness (-41 / 64) true)
                  (Tree.witness (-21 / 64) true)))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-5 / 16) true)))))
          (Tree.split
            (Tree.witness (23 / 192) false)
            (Tree.split
              (Tree.witness (7 / 64) false)
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.witness (-17 / 48) true))
      (Tree.split
        (Tree.witness (1 / 8) false)
        (Tree.witness (-21 / 64) true))))

private theorem cover5LLRRRRRRRLRLLLRRRLRRRL : Exterior false true false (⟨(-1 / 16), (0), (-3 / 8), (-5 / 16), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 16), (0), (-3 / 8), (-5 / 16), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRRRLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRRRLRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (11 / 96) false)
                (Tree.witness (-5 / 16) true))
              (Tree.witness (11 / 96) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-61 / 192) true)
                  (Tree.witness (23 / 192) false)))
              (Tree.witness (23 / 192) false)))
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.witness (-41 / 64) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (192 / 43) true)))))
        (Tree.witness (7 / 64) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-65 / 192) true)
          (Tree.witness (32 / 7) true))
        (Tree.split
          (Tree.witness (-21 / 64) true)
          (Tree.witness (64 / 15) true))))
    (Tree.split
      (Tree.witness (7 / 64) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-31 / 96) true)
          (Tree.witness (96 / 23) true))
        (Tree.witness (7 / 64) false))))

private theorem cover5LLRRRRRRRLRLLLRRRLRRRRL : Exterior false true false (⟨(-1 / 16), (0), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 16), (0), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRRRLRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRRRLRRRRRLTree : Tree :=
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
                  (Tree.witness (-5 / 16) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-11 / 32) true)
        (Tree.split
          (Tree.witness (64 / 15) true)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-23 / 64) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-21 / 64) true)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-73 / 192) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-3 / 8) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-67 / 192) true)))
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLRRRLRRRRRL : Exterior false true false (⟨(-1 / 16), (0), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 16), (0), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (3 / 8), (1 / 2)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRRRLRRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRRRLRRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (11 / 96) false)
          (Tree.witness (-43 / 64) true))
        (Tree.witness (-65 / 96) true))
      (Tree.witness (-65 / 96) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-61 / 192) true)
          (Tree.split
            (Tree.witness (-61 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-61 / 192) true)
                (Tree.witness (7 / 64) false))
              (Tree.witness (-67 / 192) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 15) true)
                (Tree.split
                  (Tree.witness (23 / 192) false)
                  (Tree.witness (-65 / 96) true)))
              (Tree.witness (-65 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-29 / 96) true)
                  (Tree.witness (48 / 11) true))
                (Tree.witness (5 / 48) false))
              (Tree.witness (-21 / 64) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-65 / 192) true))
            (Tree.split
              (Tree.witness (-2 / 3) true)
              (Tree.witness (-61 / 192) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (11 / 96) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-23 / 64) true))
            (Tree.witness (7 / 64) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-65 / 96) true)
              (Tree.witness (-61 / 192) true))
            (Tree.witness (5 / 48) false))
          (Tree.witness (-2 / 3) true)))))

private theorem cover5LLRRRRRRRLRLLLRRRLRRRRRR : Exterior false true false (⟨(-1 / 16), (0), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 16), (0), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRRRLRRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRRRLRRRRR : Exterior false true false (⟨(-1 / 16), (0), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 16), (0), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 16), (0), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 16), (0), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 16), (0), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 16), (0), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRRRLRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRRRLRRRRRR)


private theorem cover5LLRRRRRRRLRLLLRRRLRRRR : Exterior false true false (⟨(-1 / 16), (0), (-5 / 16), (-1 / 4), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 16), (0), (-5 / 16), (-1 / 4), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 16), (0), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 16), (0), (-5 / 16), (-1 / 4), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 16), (0), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 16), (0), (-5 / 16), (-1 / 4), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRRRLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRRRLRRRRR)


private theorem cover5LLRRRRRRRLRLLLRRRLRRR : Exterior false true false (⟨(-1 / 16), (0), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 16), (0), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 16), (0), (-3 / 8), (-5 / 16), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 16), (0), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 16), (0), (-5 / 16), (-1 / 4), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 16), (0), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRRRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRRRLRRRR)


private theorem cover5LLRRRRRRRLRLLLRRRLRR : Exterior false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 16), (0), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRRRLRRR)

public theorem cover5LLRRRRRRRLRLLLRRRLRR_checked : Exterior false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) := cover5LLRRRRRRRLRLLLRRRLRR

end CFM.Six.PhaseCover
