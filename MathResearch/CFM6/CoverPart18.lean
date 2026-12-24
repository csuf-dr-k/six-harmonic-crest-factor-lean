module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover1LLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (169 / 192) false)
            (Tree.witness (57 / 64) false))
          (Tree.witness (-89 / 192) true))
        (Tree.witness (37 / 48) false))
      (Tree.split
        (Tree.witness (-1) false)
        (Tree.split
          (Tree.witness (-64 / 59) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-41 / 96) true)
                (Tree.witness (-1) false))
              (Tree.witness (-48 / 43) false))
            (Tree.witness (-11 / 24) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (151 / 192) false)
              (Tree.witness (192 / 53) false))
            (Tree.split
              (Tree.witness (155 / 192) false)
              (Tree.witness (192 / 55) false)))
          (Tree.split
            (Tree.witness (145 / 192) false)
            (Tree.split
              (Tree.witness (-1 / 2) true)
              (Tree.split
                (Tree.witness (35 / 48) false)
                (Tree.split
                  (Tree.witness (-109 / 192) true)
                  (Tree.witness (45 / 64) false))))))
        (Tree.witness (45 / 64) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-103 / 192) true)
                  (Tree.split
                    (Tree.witness (96 / 29) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1) false)
                        (Tree.witness (24 / 7) false))
                      (Tree.witness (-17 / 32) true))))
                (Tree.witness (-1) false)))
            (Tree.witness (-13 / 24) true))
          (Tree.witness (-13 / 24) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (139 / 192) false)
                (Tree.witness (-192 / 185) false))
              (Tree.split
                (Tree.witness (65 / 96) false)
                (Tree.split
                  (Tree.witness (-24 / 23) false)
                  (Tree.witness (2 / 3) false))))
            (Tree.split
              (Tree.split
                (Tree.witness (73 / 96) false)
                (Tree.witness (-96 / 91) false))
              (Tree.split
                (Tree.witness (35 / 48) false)
                (Tree.witness (-192 / 169) false))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (133 / 192) false)
                (Tree.witness (-192 / 181) false))
              (Tree.split
                (Tree.witness (31 / 48) false)
                (Tree.witness (-32 / 27) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (35 / 48) false)
                (Tree.witness (-192 / 179) false))
              (Tree.split
                (Tree.witness (11 / 16) false)
                (Tree.witness (-192 / 167) false))))))))

private theorem cover1LLLLLLL : Exterior true true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 cover1LLLLLLLTree (by decide +kernel)

private def cover1LLLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-47 / 96) true)
        (Tree.witness (149 / 192) false))
      (Tree.split
        (Tree.witness (-9 / 16) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-85 / 192) true)
                (Tree.witness (-24 / 23) false))
              (Tree.split
                (Tree.witness (53 / 64) false)
                (Tree.witness (-49 / 96) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-35 / 64) true)
                  (Tree.witness (151 / 192) false))
                (Tree.witness (-33 / 64) true))
              (Tree.split
                (Tree.witness (19 / 24) false)
                (Tree.witness (-109 / 192) true))))
          (Tree.witness (-47 / 96) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (155 / 192) false)
              (Tree.witness (-32) true))
            (Tree.witness (-96) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-9 / 16) true)
              (Tree.split
                (Tree.witness (143 / 192) false)
                (Tree.witness (-19 / 32) true)))
            (Tree.witness (-19 / 32) true)))
        (Tree.witness (139 / 192) false))
      (Tree.split
        (Tree.witness (-115 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (49 / 64) false)
                (Tree.witness (-32 / 29) false))
              (Tree.split
                (Tree.witness (192 / 71) false)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-96 / 79) false))))
            (Tree.split
              (Tree.split
                (Tree.witness (145 / 192) false)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.split
                (Tree.witness (143 / 192) false)
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (71 / 96) false)
                (Tree.witness (-19 / 32) true))
              (Tree.split
                (Tree.witness (45 / 64) false)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.witness (-55 / 96) true)
              (Tree.split
                (Tree.witness (45 / 64) false)
                (Tree.witness (-60607241 / 100000000) true))))))))

private theorem cover1LLLLLLR : Exterior true true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 cover1LLLLLLRTree (by decide +kernel)


private theorem cover1LLLLLL : Exterior true true false (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover1LLLLLLL) (hr.symm ▸ cover1LLLLLLR)

private def cover1LLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-97 / 192) true)
          (Tree.witness (-19 / 48) true))
        (Tree.witness (-91 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-17 / 32) true)
                (Tree.split
                  (Tree.witness (67 / 96) false)
                  (Tree.witness (-13 / 24) true)))
              (Tree.witness (-13 / 24) true))
            (Tree.witness (-37 / 64) true))
          (Tree.witness (47 / 64) false))
        (Tree.split
          (Tree.witness (-115 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (11 / 16) false)
                  (Tree.witness (-107 / 192) true))
                (Tree.split
                  (Tree.witness (5 / 8) false)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (115 / 192) false))))
              (Tree.split
                (Tree.witness (-17 / 32) true)
                (Tree.split
                  (Tree.witness (65 / 96) false)
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.split
              (Tree.split
                (Tree.witness (-107 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (19 / 32) false))
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-115 / 192) true))))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-9 / 16) true)
          (Tree.split
            (Tree.witness (151 / 192) false)
            (Tree.witness (-97 / 192) true)))
        (Tree.witness (-103 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-115 / 192) true)
          (Tree.split
            (Tree.witness (17 / 24) false)
            (Tree.split
              (Tree.witness (145 / 192) false)
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.witness (-7 / 12) true))))

private theorem cover1LLLLLR : Exterior true true false (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true true false (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 cover1LLLLLRTree (by decide +kernel)


private theorem cover1LLLLL : Exterior true true false (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover1LLLLLL) (hr.symm ▸ cover1LLLLLR)

private def cover1LLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (131 / 192) false)
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (131 / 192) false)
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.split
                (Tree.witness (41 / 64) false)
                (Tree.witness (-50000000 / 18699419) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (47 / 64) false)
                  (Tree.witness (-27 / 64) true))
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.split
                (Tree.witness (43 / 64) false)
                (Tree.witness (-50000000 / 18699419) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-27 / 64) true)
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.witness (43 / 64) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-7 / 16) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 79) true)
                    (Tree.witness (-23 / 48) true))
                  (Tree.witness (-43 / 96) true)))
              (Tree.split
                (Tree.witness (-41 / 96) true)
                (Tree.split
                  (Tree.witness (-96 / 85) false)
                  (Tree.witness (127 / 192) false))))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-77 / 192) true)
              (Tree.witness (7 / 12) false))
            (Tree.witness (-73 / 192) true))
          (Tree.witness (-27 / 64) true))))
    (Tree.split
      (Tree.witness (41 / 64) false)
      (Tree.split
        (Tree.witness (67 / 96) false)
        (Tree.witness (37 / 64) false))))

private theorem cover1LLLLRLL : Exterior true true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 cover1LLLLRLLTree (by decide +kernel)

private def cover1LLLLRLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (17 / 24) false)
    (Tree.witness (-37 / 96) true))

private theorem cover1LLLLRLRLL : Exterior true true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) :=
  check_sound true true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 cover1LLLLRLRLLTree (by decide +kernel)

private def cover1LLLLRLRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-27 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (64 / 29) false))
            (Tree.split
              (Tree.witness (-192 / 77) true)
              (Tree.witness (-23 / 48) true)))
          (Tree.witness (64 / 31) false)))
      (Tree.split
        (Tree.witness (133 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (64 / 29) false))
            (Tree.witness (-23 / 48) true))
          (Tree.split
            (Tree.witness (192 / 89) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-15 / 32) true)
                (Tree.witness (43 / 64) false))
              (Tree.witness (-31 / 64) true))))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (17 / 24) false)
                  (Tree.witness (16 / 7) false))
                (Tree.witness (137 / 192) false))
              (Tree.witness (35 / 48) false))
            (Tree.witness (139 / 192) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-83 / 192) true)
              (Tree.split
                (Tree.witness (64 / 31) false)
                (Tree.witness (65 / 96) false)))
            (Tree.witness (-83 / 192) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 89) false)
              (Tree.split
                (Tree.witness (48 / 23) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (64 / 29) false)
                      (Tree.witness (143 / 192) false))
                    (Tree.witness (24 / 11) false))
                  (Tree.witness (64 / 31) false))))
            (Tree.split
              (Tree.witness (-23 / 48) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-91 / 192) true)
                    (Tree.witness (64 / 31) false))
                  (Tree.split
                    (Tree.witness (-13 / 24) true)
                    (Tree.witness (64 / 31) false)))
                (Tree.split
                  (Tree.witness (-15 / 32) true)
                  (Tree.split
                    (Tree.witness (-55 / 96) true)
                    (Tree.witness (96 / 47) false))))))
          (Tree.witness (48 / 23) false)))
      (Tree.split
        (Tree.witness (133 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 89) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (23 / 32) false)
                  (Tree.split
                    (Tree.witness (-109 / 192) true)
                    (Tree.witness (192 / 89) false)))
                (Tree.split
                  (Tree.witness (133 / 192) false)
                  (Tree.split
                    (Tree.witness (-115 / 192) true)
                    (Tree.witness (192 / 89) false)))))
            (Tree.witness (-31 / 64) true))
          (Tree.witness (64 / 31) false)))))

private theorem cover1LLLLRLRLRLL : Exterior true true false (⟨(-1), (-3 / 4), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) :=
  check_sound true true false (⟨(-1), (-3 / 4), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 1 cover1LLLLRLRLRLLTree (by decide +kernel)

private def cover1LLLLRLRLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-29 / 64) true)
    (Tree.split
      (Tree.split
        (Tree.witness (-7 / 16) true)
        (Tree.split
          (Tree.witness (-1 / 2) true)
          (Tree.witness (-31 / 64) true)))
      (Tree.split
        (Tree.witness (43 / 64) false)
        (Tree.witness (-97 / 192) true))))

private theorem cover1LLLLRLRLRLR : Exterior true true false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) :=
  check_sound true true false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 1 cover1LLLLRLRLRLRTree (by decide +kernel)


private theorem cover1LLLLRLRLRL : Exterior true true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 0 = (⟨(-1), (-3 / 4), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 0 = (⟨(-3 / 4), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover1LLLLRLRLRLL) (hr.symm ▸ cover1LLLLRLRLRLR)

private def cover1LLLLRLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-85 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-85 / 192) true)
          (Tree.witness (64 / 33) false))
        (Tree.split
          (Tree.witness (-27 / 64) true)
          (Tree.witness (48 / 25) false))))
    (Tree.witness (-15 / 32) true))

private theorem cover1LLLLRLRLRR : Exterior true true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) :=
  check_sound true true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 0 cover1LLLLRLRLRRTree (by decide +kernel)


private theorem cover1LLLLRLRLR : Exterior true true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover1LLLLRLRLRL) (hr.symm ▸ cover1LLLLRLRLRR)


private theorem cover1LLLLRLRL : Exterior true true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover1LLLLRLRLL) (hr.symm ▸ cover1LLLLRLRLR)

private def cover1LLLLRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (21 / 32) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (125 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (16 / 7) false)
                  (Tree.witness (45 / 64) false))
                (Tree.witness (127 / 192) false)))
            (Tree.witness (21 / 32) false))
          (Tree.split
            (Tree.split
              (Tree.witness (21 / 32) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (96 / 43) false)
                    (Tree.witness (137 / 192) false))
                  (Tree.witness (45 / 64) false))
                (Tree.witness (43 / 64) false)))
            (Tree.witness (2 / 3) false)))
        (Tree.split
          (Tree.witness (131 / 192) false)
          (Tree.witness (131 / 192) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (19 / 32) false)
              (Tree.split
                (Tree.witness (5 / 8) false)
                (Tree.witness (-7 / 16) true)))
            (Tree.witness (109 / 192) false))
          (Tree.split
            (Tree.split
              (Tree.witness (29 / 48) false)
              (Tree.witness (192 / 101) false))
            (Tree.witness (37 / 64) false)))
        (Tree.witness (29 / 48) false))))

private theorem cover1LLLLRLRR : Exterior true true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) 3 cover1LLLLRLRRTree (by decide +kernel)


private theorem cover1LLLLRLR : Exterior true true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover1LLLLRLRL) (hr.symm ▸ cover1LLLLRLRR)


private theorem cover1LLLLRL : Exterior true true false (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover1LLLLRLL) (hr.symm ▸ cover1LLLLRLR)

private def cover1LLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-13 / 32) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-43 / 96) true)
                (Tree.witness (41 / 64) false))
              (Tree.witness (-15 / 32) true))
            (Tree.witness (-23 / 48) true))
          (Tree.witness (-89 / 192) true)))
      (Tree.split
        (Tree.witness (121 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.witness (5 / 8) false)
            (Tree.split
              (Tree.witness (115 / 192) false)
              (Tree.split
                (Tree.witness (-49 / 96) true)
                (Tree.witness (7 / 12) false))))
          (Tree.witness (35 / 64) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (131 / 192) false)
            (Tree.witness (-15 / 32) true))
          (Tree.witness (-29 / 64) true))
        (Tree.witness (-11 / 24) true))
      (Tree.split
        (Tree.witness (21 / 32) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (127 / 192) false)
              (Tree.witness (43 / 64) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 24) true)
                (Tree.witness (61 / 96) false))
              (Tree.witness (-35 / 64) true)))
          (Tree.witness (113 / 192) false)))))

private theorem cover1LLLLRR : Exterior true true false (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true true false (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 cover1LLLLRRTree (by decide +kernel)


private theorem cover1LLLLR : Exterior true true false (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover1LLLLRL) (hr.symm ▸ cover1LLLLRR)


private theorem cover1LLLL : Exterior true true false (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover1LLLLL) (hr.symm ▸ cover1LLLLR)

private def cover1LLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-96 / 85) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-32 / 29) false)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (-50000000 / 38852541) false)))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 85) false)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (-192 / 163) false)))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover1LLLRL : Exterior true true false (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true true false (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 cover1LLLRLTree (by decide +kernel)

private def cover1LLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-19 / 48) true)
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.witness (-192 / 65) true)))))
      (Tree.witness (-50000000 / 18699419) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-64 / 23) true))
                (Tree.witness (-50000000 / 18699419) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (59 / 96) false)
                (Tree.witness (-50000000 / 18699419) true)))
            (Tree.witness (-50000000 / 38852541) false)))
        (Tree.split
          (Tree.witness (-64 / 21) true)
          (Tree.split
            (Tree.witness (-16 / 5) true)
            (Tree.split
              (Tree.witness (-96 / 31) true)
              (Tree.split
                (Tree.witness (17 / 32) false)
                (Tree.witness (-3) true))))))
      (Tree.witness (-48 / 17) true)))

private theorem cover1LLLRRLL : Exterior true true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 cover1LLLRRLLTree (by decide +kernel)

private def cover1LLLRRLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 18699419) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.split
                  (Tree.witness (64 / 33) false)
                  (Tree.split
                    (Tree.witness (96 / 49) false)
                    (Tree.witness (-50000000 / 18699419) true))))
              (Tree.split
                (Tree.witness (-8 / 7) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-7 / 12) true)
                      (Tree.witness (192 / 95) false))
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.witness (-13 / 24) true))))
            (Tree.witness (2) false))
          (Tree.witness (-50000000 / 18699419) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-6 / 5) false)
            (Tree.witness (96 / 49) false))
          (Tree.witness (-50000000 / 18699419) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.split
                  (Tree.witness (192 / 101) false)
                  (Tree.witness (-192 / 71) true)))
              (Tree.witness (-15 / 32) true)))
          (Tree.witness (-50000000 / 18699419) true))
        (Tree.witness (-50000000 / 38852541) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-13 / 24) true)
            (Tree.split
              (Tree.witness (192 / 101) false)
              (Tree.witness (-17 / 32) true)))
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.witness (192 / 109) false))
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (96 / 55) false)
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.witness (-50000000 / 38852541) false))))))
        (Tree.split
          (Tree.witness (-17 / 32) true)
          (Tree.witness (-50000000 / 38852541) false)))))

private theorem cover1LLLRRLRLLL : Exterior true true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 cover1LLLRRLRLLLTree (by decide +kernel)

private def cover1LLLRRLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (24 / 13) false)
        (Tree.witness (-192 / 61) true))
      (Tree.witness (192 / 103) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-43 / 96) true)
          (Tree.split
            (Tree.witness (-96 / 35) true)
            (Tree.witness (32 / 19) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 35) true)
                (Tree.witness (-95 / 192) true))
              (Tree.witness (-33 / 64) true))
            (Tree.witness (-95 / 192) true))
          (Tree.witness (-32 / 11) true)))
      (Tree.split
        (Tree.witness (16 / 9) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-49 / 96) true)
            (Tree.witness (-101 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 107) false)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (192 / 109) false)
                  (Tree.witness (-37 / 64) true))))
            (Tree.witness (96 / 55) false))))))

private theorem cover1LLLRRLRLLR : Exterior true true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound true true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 0 cover1LLLRRLRLLRTree (by decide +kernel)


private theorem cover1LLLRRLRLL : Exterior true true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover1LLLRRLRLLL) (hr.symm ▸ cover1LLLRRLRLLR)

private def cover1LLLRRLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-50000000 / 38852541) false)
    (Tree.split
      (Tree.witness (-192 / 67) true)
      (Tree.split
        (Tree.witness (-64 / 23) true)
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 39) false)
            (Tree.witness (-192 / 61) true))
          (Tree.witness (-16 / 5) true)))))

private theorem cover1LLLRRLRLR : Exterior true true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) :=
  check_sound true true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) 4 cover1LLLRRLRLRTree (by decide +kernel)


private theorem cover1LLLRRLRL : Exterior true true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover1LLLRRLRLL) (hr.symm ▸ cover1LLLRRLRLR)

private def cover1LLLRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (96 / 49) false))
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (64 / 31) false))
              (Tree.witness (-50000000 / 38852541) false))))
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-9 / 16) true)
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (-64 / 47) false))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 61) true)
            (Tree.split
              (Tree.witness (192 / 101) false)
              (Tree.witness (-32 / 23) false)))
          (Tree.witness (24 / 13) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-32 / 11) true)
                    (Tree.split
                      (Tree.witness (-49 / 96) true)
                      (Tree.witness (32 / 17) false)))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-103 / 192) true)
                      (Tree.witness (55 / 96) false))
                    (Tree.witness (-53 / 96) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-96 / 31) true)
                    (Tree.witness (-31 / 64) true))
                  (Tree.witness (-103 / 192) true)))
              (Tree.witness (-48 / 37) false))
            (Tree.split
              (Tree.witness (37 / 64) false)
              (Tree.witness (-96 / 73) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-35 / 64) true)
                (Tree.witness (-35 / 64) true))
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (192 / 107) false)
                  (Tree.witness (-9 / 16) true))))
            (Tree.split
              (Tree.witness (29 / 48) false)
              (Tree.witness (-32 / 23) false))))))
    (Tree.witness (-96 / 71) false))

private theorem cover1LLLRRLRR : Exterior true true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 cover1LLLRRLRRTree (by decide +kernel)


private theorem cover1LLLRRLR : Exterior true true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover1LLLRRLRL) (hr.symm ▸ cover1LLLRRLRR)


private theorem cover1LLLRRL : Exterior true true false (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover1LLLRRLL) (hr.symm ▸ cover1LLLRRLR)

private def cover1LLLRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-89 / 192) true)
                (Tree.witness (-89 / 192) true))
              (Tree.witness (-50000000 / 18699419) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-95 / 192) true))
              (Tree.witness (-50000000 / 18699419) true))))
        (Tree.split
          (Tree.witness (-192 / 71) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-13 / 24) true)
              (Tree.witness (-50000000 / 18699419) true))
            (Tree.witness (-107 / 192) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-7 / 16) true)
              (Tree.witness (-50000000 / 18699419) true))
            (Tree.split
              (Tree.witness (9 / 16) false)
              (Tree.witness (-50000000 / 18699419) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-23 / 48) true)
              (Tree.witness (-3) true))
            (Tree.split
              (Tree.witness (-1 / 2) true)
              (Tree.witness (-48 / 17) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (-25 / 64) true)
            (Tree.split
              (Tree.witness (-33 / 64) true)
              (Tree.witness (-64 / 23) true)))
          (Tree.witness (-23 / 48) true))))
    (Tree.witness (-192 / 67) true))

private theorem cover1LLLRRRLL : Exterior true true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 3 cover1LLLRRRLLTree (by decide +kernel)

private def cover1LLLRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (109 / 192) false))
              (Tree.witness (-50000000 / 18699419) true))
            (Tree.split
              (Tree.witness (37 / 64) false)
              (Tree.witness (-50000000 / 38852541) false)))
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (53 / 96) false))
              (Tree.witness (-50000000 / 38852541) false))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-53 / 96) true)
              (Tree.witness (-50000000 / 18699419) true))
            (Tree.split
              (Tree.witness (115 / 192) false)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (9 / 16) false))))
          (Tree.witness (-113 / 192) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (7 / 12) false)
          (Tree.split
            (Tree.split
              (Tree.witness (9 / 16) false)
              (Tree.witness (-3) true))
            (Tree.witness (35 / 64) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-25 / 48) true)
              (Tree.witness (-192 / 65) true))
            (Tree.witness (15 / 32) false))
          (Tree.split
            (Tree.witness (-9 / 16) true)
            (Tree.witness (103 / 192) false)))))
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.witness (-192 / 59) true)))

private theorem cover1LLLRRRLR : Exterior true true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 cover1LLLRRRLRTree (by decide +kernel)


private theorem cover1LLLRRRL : Exterior true true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover1LLLRRRLL) (hr.symm ▸ cover1LLLRRRLR)

private def cover1LLLRRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-101 / 192) true)
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.split
            (Tree.witness (-53 / 96) true)
            (Tree.witness (-50000000 / 38852541) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (-9 / 16) true)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-29 / 48) true))
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-113 / 192) true)))
      (Tree.witness (-37 / 64) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-33 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 71) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-25 / 48) true)
                      (Tree.witness (-64 / 49) false))
                    (Tree.witness (-29 / 64) true)))
                (Tree.witness (-97 / 192) true))
              (Tree.witness (-31 / 64) true)))
          (Tree.split
            (Tree.witness (-13 / 24) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-107 / 192) true))
              (Tree.witness (-97 / 192) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (-13 / 24) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (12 / 7) false)
                    (Tree.witness (-13 / 24) true))
                  (Tree.witness (32 / 19) false))
                (Tree.witness (-109 / 192) true))
              (Tree.witness (-49 / 96) true)))
          (Tree.witness (-107 / 192) true)))
      (Tree.witness (-35 / 64) true)))

private theorem cover1LLLRRRRLL : Exterior true true false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) :=
  check_sound true true false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 4 cover1LLLRRRRLLTree (by decide +kernel)

private def cover1LLLRRRRLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-50000000 / 38852541) false)
    (Tree.split
      (Tree.witness (-4 / 3) false)
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover1LLLRRRRLRL : Exterior true true false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) :=
  check_sound true true false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 0 cover1LLLRRRRLRLTree (by decide +kernel)

private def cover1LLLRRRRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 49) false)
          (Tree.split
            (Tree.witness (-32 / 11) true)
            (Tree.witness (-85 / 192) true)))
        (Tree.witness (-3) true))
      (Tree.witness (-4 / 3) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 49) false)
              (Tree.split
                (Tree.witness (192 / 115) false)
                (Tree.witness (-192 / 145) false)))
            (Tree.split
              (Tree.witness (-192 / 139) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-9 / 16) true)
                  (Tree.witness (-192 / 137) false))
                (Tree.witness (-192 / 139) false))))
          (Tree.split
            (Tree.witness (48 / 29) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-27 / 64) true)
                (Tree.split
                  (Tree.witness (-9 / 16) true)
                  (Tree.witness (-24 / 17) false)))
              (Tree.witness (8 / 5) false))))
        (Tree.split
          (Tree.witness (-64 / 47) false)
          (Tree.split
            (Tree.witness (64 / 41) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 41) false)
                  (Tree.witness (-24 / 17) false))
                (Tree.witness (-48 / 35) false))
              (Tree.witness (3 / 2) false)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 73) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-4 / 3) false)
              (Tree.split
                (Tree.witness (48 / 29) false)
                (Tree.witness (-192 / 143) false)))
            (Tree.witness (-107 / 192) true)))
        (Tree.witness (-48 / 35) false))))

private theorem cover1LLLRRRRLRRL : Exterior true true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) :=
  check_sound true true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 1 cover1LLLRRRRLRRLTree (by decide +kernel)

private def cover1LLLRRRRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 23) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-9 / 16) true)
                (Tree.witness (-96 / 71) false))
              (Tree.witness (-107 / 192) true)))
          (Tree.witness (-33 / 64) true))
        (Tree.witness (-31 / 64) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-4 / 3) false)
          (Tree.split
            (Tree.witness (-48 / 17) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-15 / 32) true))
                (Tree.witness (-96 / 31) true))
              (Tree.witness (-64 / 47) false))))
        (Tree.split
          (Tree.witness (-192 / 59) true)
          (Tree.witness (-85 / 192) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-103 / 192) true))
      (Tree.witness (-192 / 61) true)))

private theorem cover1LLLRRRRLRRRL : Exterior true true false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) :=
  check_sound true true false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 2 cover1LLLRRRRLRRRLTree (by decide +kernel)

private def cover1LLLRRRRLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-101 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 47) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (-32 / 23) false)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.witness (-24 / 17) false))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (-32 / 23) false)
                    (Tree.witness (-60607241 / 100000000) true))))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-41 / 96) true)
                (Tree.split
                  (Tree.witness (-24 / 17) false)
                  (Tree.witness (-85 / 192) true)))
              (Tree.witness (-16 / 11) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (96 / 61) false)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-83 / 192) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 133) false)
                    (Tree.split
                      (Tree.witness (-16 / 11) false)
                      (Tree.witness (48 / 13) true)))
                  (Tree.witness (192 / 125) false)))
              (Tree.split
                (Tree.witness (-19 / 32) true)
                (Tree.witness (-96 / 65) false))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-7 / 12) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-29 / 64) true)
                      (Tree.split
                        (Tree.witness (-13 / 32) true)
                        (Tree.witness (-60607241 / 100000000) true)))
                    (Tree.witness (-7 / 12) true))
                  (Tree.witness (-33 / 64) true)))
              (Tree.witness (-113 / 192) true))
            (Tree.witness (-37 / 64) true)))))
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (-64 / 45) false)
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover1LLLRRRRLRRRR : Exterior true true false (⟨(-1 / 4), (0), (-1 / 4), (0), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) :=
  check_sound true true false (⟨(-1 / 4), (0), (-1 / 4), (0), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 2 cover1LLLRRRRLRRRRTree (by decide +kernel)


private theorem cover1LLLRRRRLRRR : Exterior true true false (⟨(-1 / 4), (0), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 1 = (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 1 = (⟨(-1 / 4), (0), (-1 / 4), (0), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1 / 4), (0), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 1 (hl.symm ▸ cover1LLLRRRRLRRRL) (hr.symm ▸ cover1LLLRRRRLRRRR)


private theorem cover1LLLRRRRLRR : Exterior true true false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 0 = (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 0 = (⟨(-1 / 4), (0), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 0 (hl.symm ▸ cover1LLLRRRRLRRL) (hr.symm ▸ cover1LLLRRRRLRRR)


private theorem cover1LLLRRRRLR : Exterior true true false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) 4 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) 4 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover1LLLRRRRLRL) (hr.symm ▸ cover1LLLRRRRLRR)


private theorem cover1LLLRRRRL : Exterior true true false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover1LLLRRRRLL) (hr.symm ▸ cover1LLLRRRRLR)

private def cover1LLLRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 49) false)
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-53 / 96) true)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (-96 / 73) false)
                  (Tree.witness (-113 / 192) true))))
            (Tree.split
              (Tree.witness (13 / 24) false)
              (Tree.witness (-192 / 143) false)))
          (Tree.witness (-7 / 12) true))
        (Tree.witness (-19 / 32) true)))
    (Tree.split
      (Tree.witness (-48 / 37) false)
      (Tree.split
        (Tree.witness (-4 / 3) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-4 / 3) false))
            (Tree.witness (-65 / 96) true))
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover1LLLRRRRR : Exterior true true false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true true false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 cover1LLLRRRRRTree (by decide +kernel)


private theorem cover1LLLRRRR : Exterior true true false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover1LLLRRRRL) (hr.symm ▸ cover1LLLRRRRR)


private theorem cover1LLLRRR : Exterior true true false (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover1LLLRRRL) (hr.symm ▸ cover1LLLRRRR)


private theorem cover1LLLRR : Exterior true true false (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover1LLLRRL) (hr.symm ▸ cover1LLLRRR)


private theorem cover1LLLR : Exterior true true false (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover1LLLRL) (hr.symm ▸ cover1LLLRR)


private theorem cover1LLL : Exterior true true false (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) 3 = (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) 3 = (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) 3 (hl.symm ▸ cover1LLLL) (hr.symm ▸ cover1LLLR)

public theorem cover1LLL_checked : Exterior true true false (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) := cover1LLL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (-48 / 37) false))
      (Tree.witness (-50000000 / 18699419) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (-192 / 149) false)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 149) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-50000000 / 38852541) false)))))
        (Tree.witness (-48 / 37) false))
      (Tree.witness (-50000000 / 38852541) false)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRRLLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 149) false)
          (Tree.split
            (Tree.split
              (Tree.witness (5 / 32) false)
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-50000000 / 38852541) false))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.witness (-48 / 37) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRRLLRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRRLLRRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-48 / 37) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRRLLRRLLL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (67 / 128), (135 / 256), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (67 / 128), (135 / 256), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRRLLRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRRLLRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (-48 / 37) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-48 / 37) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-192 / 149) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-192 / 149) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-48 / 37) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-48 / 37) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-59 / 96) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-48 / 37) false))))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (-17 / 64) true))
        (Tree.witness (-48 / 37) false))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRRLLRRLLRL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-3 / 8), (67 / 128), (135 / 256), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-3 / 8), (67 / 128), (135 / 256), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRRLLRRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRRLLRRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 149) false)
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-39 / 64) true)
                  (Tree.witness (-17 / 64) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-59 / 96) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-59 / 96) true)
                  (Tree.witness (5 / 32) false))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (-59 / 96) true))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-59 / 96) true))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-60607241 / 100000000) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRRLLRRLLRR : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-97 / 256), (-3 / 8), (67 / 128), (135 / 256), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-89 / 512), (-11 / 64), (-97 / 256), (-3 / 8), (67 / 128), (135 / 256), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRRLLRRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRRLLRRLLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (67 / 128), (135 / 256), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (67 / 128), (135 / 256), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) 0 = (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-3 / 8), (67 / 128), (135 / 256), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (67 / 128), (135 / 256), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) 0 = (⟨(-89 / 512), (-11 / 64), (-97 / 256), (-3 / 8), (67 / 128), (135 / 256), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (67 / 128), (135 / 256), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRRLLRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRRLLRRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRRLLRRLL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (67 / 128), (135 / 256), (19 / 32), (153 / 256), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (67 / 128), (135 / 256), (19 / 32), (153 / 256), (17 / 64), (35 / 128)⟩ : Box) 4 = (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (67 / 128), (135 / 256), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (67 / 128), (135 / 256), (19 / 32), (153 / 256), (17 / 64), (35 / 128)⟩ : Box) 4 = (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (67 / 128), (135 / 256), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (67 / 128), (135 / 256), (19 / 32), (153 / 256), (17 / 64), (35 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRRLLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRRLLRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRRLLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.witness (15679283 / 100000000) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (-48 / 37) false))
        (Tree.split
          (Tree.split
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
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (-192 / 149) false))))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-48 / 37) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 37) false)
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
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-59 / 96) true))))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (15679283 / 100000000) false))))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRRLLRRLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRRLLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRRLLRRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (67 / 128), (135 / 256), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (67 / 128), (135 / 256), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 3 = (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (67 / 128), (135 / 256), (19 / 32), (153 / 256), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (67 / 128), (135 / 256), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 3 = (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (67 / 128), (135 / 256), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRRLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRRLLRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRRLLRRRTree : Tree :=
  (Tree.witness (-48 / 37) false)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRRLLRRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (135 / 256), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (135 / 256), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRRLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRRLLRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 2 = (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (67 / 128), (135 / 256), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 2 = (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (135 / 256), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRRLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRRLLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 1 = (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 1 = (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRRLL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 0 = (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 0 = (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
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
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.split
                      (Tree.witness (-50000000 / 38852541) false)
                      (Tree.witness (-1638027 / 6250000) true))))))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-48 / 37) false))))
            (Tree.witness (-1638027 / 6250000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRRLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (9 / 32)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (9 / 32)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (9 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-192 / 149) false)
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
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (-192 / 149) false)))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-50000000 / 38852541) false))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 3 = (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 3 = (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRRR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRR_checked : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRR
private def cover5LLRRRRRRRLRLLLRLRLRLRRRLLTree : Tree :=
  (Tree.witness (-125 / 192) true)

private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRLL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (192 / 41) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 43) true)
                (Tree.witness (-64 / 49) false))
              (Tree.witness (32 / 7) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.split
                    (Tree.witness (-125 / 192) true)
                    (Tree.witness (192 / 43) true)))
                (Tree.witness (-41 / 64) true))
              (Tree.witness (-41 / 64) true)))
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 43) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (32 / 7) true)
                          (Tree.split
                            (Tree.witness (-61 / 96) true)
                            (Tree.split
                              (Tree.witness (-60607241 / 100000000) true)
                              (Tree.witness (192 / 43) true))))
                        (Tree.witness (32 / 7) true)))
                    (Tree.witness (32 / 7) true))))
              (Tree.witness (192 / 41) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.witness (-48 / 37) false))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 43) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.split
          (Tree.witness (-64 / 49) false)
          (Tree.split
            (Tree.witness (-4 / 3) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-61 / 96) true)
                    (Tree.witness (192 / 43) true))
                  (Tree.split
                    (Tree.witness (-96 / 73) false)
                    (Tree.split
                      (Tree.witness (-4 / 3) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (192 / 43) true)
                          (Tree.witness (-192 / 145) false))
                        (Tree.witness (192 / 43) true)))))
                (Tree.witness (-96 / 73) false))
              (Tree.split
                (Tree.witness (192 / 43) true)
                (Tree.witness (-60607241 / 100000000) true)))))))
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.witness (192 / 41) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (32 / 7) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRLRL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.split
          (Tree.witness (-31 / 48) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 43) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-31 / 48) true)
                    (Tree.witness (32 / 7) true))
                  (Tree.split
                    (Tree.witness (-61 / 96) true)
                    (Tree.witness (48 / 11) true))))
              (Tree.witness (32 / 7) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 43) true)
                  (Tree.split
                    (Tree.witness (-31 / 48) true)
                    (Tree.witness (192 / 43) true)))
                (Tree.witness (-121 / 192) true))
              (Tree.witness (192 / 43) true)))))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-61 / 96) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-121 / 192) true)
                            (Tree.split
                              (Tree.witness (-60607241 / 100000000) true)
                              (Tree.witness (48 / 11) true)))
                          (Tree.witness (-31 / 48) true))
                        (Tree.witness (-31 / 48) true))
                      (Tree.witness (-60607241 / 100000000) true))))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))))
    (Tree.split
      (Tree.witness (192 / 43) true)
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRLRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRLR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 0 = (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 0 = (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (1 / 4), (3 / 8)⟩ : Box) 4 = (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (1 / 4), (3 / 8)⟩ : Box) 4 = (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (1 / 4), (3 / 8)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRLR)

public theorem cover5LLRRRRRRRLRLLLRLRLRLRRRL_checked : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (1 / 4), (3 / 8)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLRLRRRL
private def cover5LLRRRRRRRLRRLRRLLRRRRLLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-32 / 23) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-43 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-64 / 47) false)
                      (Tree.split
                        (Tree.witness (-64 / 47) false)
                        (Tree.split
                          (Tree.witness (-192 / 139) false)
                          (Tree.split
                            (Tree.witness (25 / 192) false)
                            (Tree.witness (-64 / 47) false)))))
                    (Tree.witness (-192 / 139) false))
                  (Tree.witness (-96 / 71) false))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-43 / 64) true)
                      (Tree.split
                        (Tree.witness (-48 / 35) false)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (96 / 23) true)
                            (Tree.witness (-48 / 35) false))
                          (Tree.witness (64 / 15) true))))
                    (Tree.split
                      (Tree.witness (1 / 8) false)
                      (Tree.split
                        (Tree.witness (-48 / 35) false)
                        (Tree.witness (25 / 192) false))))
                  (Tree.witness (-64 / 47) false)))
              (Tree.split
                (Tree.split
                  (Tree.witness (23 / 192) false)
                  (Tree.witness (-192 / 139) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-65 / 96) true)
                    (Tree.witness (11 / 96) false))
                  (Tree.witness (-67 / 96) true)))))
          (Tree.split
            (Tree.witness (11 / 96) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 35) false)
                (Tree.split
                  (Tree.witness (1 / 8) false)
                  (Tree.witness (-64 / 47) false)))
              (Tree.witness (11 / 96) false))))
        (Tree.witness (-96 / 71) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-137 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 23) true)
                  (Tree.witness (-133 / 192) true))
                (Tree.witness (-67 / 96) true))
              (Tree.witness (-45 / 64) true)))
          (Tree.split
            (Tree.witness (-137 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-67 / 96) true)
                      (Tree.witness (96 / 23) true))
                    (Tree.witness (23 / 192) false))
                  (Tree.witness (-11 / 16) true))
                (Tree.witness (-67 / 96) true))
              (Tree.witness (-67 / 96) true))))
        (Tree.witness (-45 / 64) true))))

private theorem cover5LLRRRRRRRLRRLRRLLRRRRLLLL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (3 / 8), (7 / 16)⟩ : Box) 0 cover5LLRRRRRRRLRRLRRLLRRRRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRRLRRLLRRRRLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 139) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-53 / 192) true)
                (Tree.witness (-64 / 47) false))
              (Tree.split
                (Tree.witness (96 / 23) true)
                (Tree.witness (-48 / 35) false))))
          (Tree.witness (-55 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 35) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-64 / 47) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 139) false)
                    (Tree.witness (-9 / 32) true))
                  (Tree.split
                    (Tree.witness (-48 / 35) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-48 / 35) false))))
          (Tree.witness (-7 / 24) true)))
      (Tree.witness (-192 / 139) false))
    (Tree.split
      (Tree.witness (192 / 47) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 47) false)
          (Tree.witness (96 / 23) true))
        (Tree.witness (-32 / 23) false))))

private theorem cover5LLRRRRRRRLRRLRRLLRRRRLLLRL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) 1 cover5LLRRRRRRRLRRLRRLLRRRRLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRRLRRLLRRRRLLLRRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (192 / 47) true))
            (Tree.split
              (Tree.witness (-55 / 192) true)
              (Tree.split
                (Tree.witness (96 / 23) true)
                (Tree.split
                  (Tree.witness (192 / 47) true)
                  (Tree.split
                    (Tree.witness (-48 / 35) false)
                    (Tree.witness (-55 / 192) true))))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-9 / 32) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-32 / 23) false))))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 35) false)
          (Tree.witness (-55 / 192) true))
        (Tree.split
          (Tree.witness (-64 / 47) false)
          (Tree.witness (-7 / 24) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (96 / 23) true)
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 23) true)
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 23) true)
                (Tree.split
                  (Tree.witness (96 / 23) true)
                  (Tree.witness (-32 / 23) false)))
              (Tree.witness (64 / 15) true)))
          (Tree.witness (96 / 23) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 139) false)
          (Tree.witness (96 / 23) true))
        (Tree.split
          (Tree.witness (-48 / 35) false)
          (Tree.split
            (Tree.witness (-192 / 139) false)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 47) true)
                (Tree.witness (-48 / 35) false))
              (Tree.witness (96 / 23) true)))))))

private theorem cover5LLRRRRRRRLRRLRRLLRRRRLLLRRLLLLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (7 / 8), (29 / 32), (7 / 16), (15 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (7 / 8), (29 / 32), (7 / 16), (15 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRRLRRLLRRRRLLLRRLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRRLRRLLRRRRLLLRRLLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-9 / 32) true)
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 23) true)
                (Tree.witness (1 / 8) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (1 / 8) false)
                      (Tree.witness (96 / 23) true))
                    (Tree.witness (23 / 192) false))
                  (Tree.witness (-9 / 32) true))
                (Tree.split
                  (Tree.witness (23 / 192) false)
                  (Tree.witness (-55 / 192) true)))))
          (Tree.witness (23 / 192) false))
        (Tree.witness (-7 / 24) true))
      (Tree.split
        (Tree.witness (23 / 192) false)
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 139) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-48 / 35) false)
                  (Tree.split
                    (Tree.witness (-48 / 35) false)
                    (Tree.split
                      (Tree.witness (-9 / 32) true)
                      (Tree.witness (192 / 47) true))))
                (Tree.witness (-192 / 139) false))
              (Tree.witness (-64 / 47) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 8) false)
              (Tree.witness (-192 / 139) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-11 / 16) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (1 / 8) false)
                      (Tree.witness (-131 / 192) true))
                    (Tree.witness (-131 / 192) true)))
                (Tree.witness (23 / 192) false))
              (Tree.witness (-11 / 16) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (-19 / 64) true)
            (Tree.split
              (Tree.witness (-7 / 24) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 139) false)
                  (Tree.witness (-19 / 64) true))
                (Tree.witness (-55 / 192) true))))
          (Tree.split
            (Tree.witness (-19 / 64) true)
            (Tree.split
              (Tree.witness (-55 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-7 / 24) true)
                      (Tree.witness (-65 / 96) true))
                    (Tree.witness (-65 / 96) true))
                  (Tree.witness (-7 / 24) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 139) false)
                    (Tree.witness (-65 / 96) true))
                  (Tree.witness (-19 / 64) true)))))))
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 139) false)
          (Tree.witness (23 / 192) false))
        (Tree.witness (-9 / 32) true))))

private theorem cover5LLRRRRRRRLRRLRRLLRRRRLLLRRLLLLRL : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-1 / 4), (-15 / 64), (5 / 8), (21 / 32), (7 / 8), (29 / 32), (7 / 16), (15 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-9 / 64), (-1 / 8), (-1 / 4), (-15 / 64), (5 / 8), (21 / 32), (7 / 8), (29 / 32), (7 / 16), (15 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRRLRRLLRRRRLLLRRLLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRRLRRLLRRRRLLLRRLLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (96 / 23) true)
          (Tree.split
            (Tree.witness (1 / 8) false)
            (Tree.witness (-43 / 64) true)))
        (Tree.witness (96 / 23) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (1 / 8) false)
            (Tree.witness (96 / 23) true))
          (Tree.witness (23 / 192) false))
        (Tree.witness (192 / 47) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 47) true)
                (Tree.split
                  (Tree.witness (-11 / 16) true)
                  (Tree.witness (192 / 47) true)))
              (Tree.witness (-131 / 192) true))
            (Tree.witness (-11 / 16) true))
          (Tree.witness (-11 / 16) true))
        (Tree.split
          (Tree.witness (192 / 47) true)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 47) true)
              (Tree.split
                (Tree.witness (192 / 47) true)
                (Tree.split
                  (Tree.witness (-131 / 192) true)
                  (Tree.witness (192 / 47) true))))
            (Tree.witness (96 / 23) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-32 / 23) false)
            (Tree.witness (-131 / 192) true))
          (Tree.witness (-131 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 47) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-9 / 32) true)
                    (Tree.witness (1 / 8) false))
                  (Tree.witness (-7 / 24) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 139) false)
                  (Tree.witness (-9 / 32) true))
                (Tree.witness (-32 / 23) false)))
            (Tree.witness (192 / 47) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (1 / 8) false)
                  (Tree.witness (-55 / 192) true))
                (Tree.witness (1 / 8) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-131 / 192) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-7 / 24) true)
                      (Tree.witness (96 / 23) true))
                    (Tree.split
                      (Tree.witness (-7 / 24) true)
                      (Tree.witness (-131 / 192) true))))
                (Tree.split
                  (Tree.witness (-65 / 96) true)
                  (Tree.witness (-9 / 32) true))))
            (Tree.split
              (Tree.witness (96 / 23) true)
              (Tree.split
                (Tree.witness (-65 / 96) true)
                (Tree.split
                  (Tree.witness (-133 / 192) true)
                  (Tree.witness (192 / 47) true)))))))))

private theorem cover5LLRRRRRRRLRRLRRLLRRRRLLLRRLLLLRR : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-15 / 64), (-7 / 32), (5 / 8), (21 / 32), (7 / 8), (29 / 32), (7 / 16), (15 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-9 / 64), (-1 / 8), (-15 / 64), (-7 / 32), (5 / 8), (21 / 32), (7 / 8), (29 / 32), (7 / 16), (15 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRRLRRLLRRRRLLLRRLLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRRLRRLLRRRRLLLRRLLLLR : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (7 / 8), (29 / 32), (7 / 16), (15 / 32)⟩ : Box) := by
  have hl : left (⟨(-9 / 64), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (7 / 8), (29 / 32), (7 / 16), (15 / 32)⟩ : Box) 1 = (⟨(-9 / 64), (-1 / 8), (-1 / 4), (-15 / 64), (5 / 8), (21 / 32), (7 / 8), (29 / 32), (7 / 16), (15 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-9 / 64), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (7 / 8), (29 / 32), (7 / 16), (15 / 32)⟩ : Box) 1 = (⟨(-9 / 64), (-1 / 8), (-15 / 64), (-7 / 32), (5 / 8), (21 / 32), (7 / 8), (29 / 32), (7 / 16), (15 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-9 / 64), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (7 / 8), (29 / 32), (7 / 16), (15 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRRLRRLLRRRRLLLRRLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRLLRRRRLLLRRLLLLRR)


private theorem cover5LLRRRRRRRLRRLRRLLRRRRLLLRRLLLL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (7 / 8), (29 / 32), (7 / 16), (15 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (7 / 8), (29 / 32), (7 / 16), (15 / 32)⟩ : Box) 0 = (⟨(-5 / 32), (-9 / 64), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (7 / 8), (29 / 32), (7 / 16), (15 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (7 / 8), (29 / 32), (7 / 16), (15 / 32)⟩ : Box) 0 = (⟨(-9 / 64), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (7 / 8), (29 / 32), (7 / 16), (15 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (7 / 8), (29 / 32), (7 / 16), (15 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRRLRRLLRRRRLLLRRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRLLRRRRLLLRRLLLLR)

private def cover5LLRRRRRRRLRRLRRLLRRRRLLLRRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.witness (96 / 23) true))
    (Tree.split
      (Tree.witness (-29 / 96) true)
      (Tree.split
        (Tree.witness (-55 / 192) true)
        (Tree.split
          (Tree.witness (96 / 23) true)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 47) true)
              (Tree.split
                (Tree.witness (-19 / 64) true)
                (Tree.witness (96 / 23) true)))
            (Tree.witness (-29 / 96) true))))))

private theorem cover5LLRRRRRRRLRRLRRLLRRRRLLLRRLLLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (7 / 8), (29 / 32), (15 / 32), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (7 / 8), (29 / 32), (15 / 32), (1 / 2)⟩ : Box) 0 cover5LLRRRRRRRLRRLRRLLRRRRLLLRRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRRLRRLLRRRRLLLRRLLL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (7 / 8), (29 / 32), (7 / 16), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (7 / 8), (29 / 32), (7 / 16), (1 / 2)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (7 / 8), (29 / 32), (7 / 16), (15 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (7 / 8), (29 / 32), (7 / 16), (1 / 2)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (7 / 8), (29 / 32), (15 / 32), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (7 / 8), (29 / 32), (7 / 16), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRRLRRLLRRRRLLLRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRLLRRRRLLLRRLLLR)

private def cover5LLRRRRRRRLRRLRRLLRRRRLLLRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.witness (-192 / 139) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.witness (-48 / 35) false))
                (Tree.witness (96 / 23) true))
              (Tree.split
                (Tree.witness (1 / 8) false)
                (Tree.witness (192 / 47) true)))
            (Tree.witness (192 / 47) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-53 / 192) true)
                (Tree.split
                  (Tree.witness (1 / 8) false)
                  (Tree.witness (-48 / 35) false)))
              (Tree.witness (23 / 192) false))
            (Tree.witness (-9 / 32) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 35) false)
            (Tree.split
              (Tree.witness (-192 / 139) false)
              (Tree.split
                (Tree.witness (-32 / 23) false)
                (Tree.split
                  (Tree.witness (96 / 23) true)
                  (Tree.witness (-48 / 35) false)))))
          (Tree.witness (-32 / 23) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (1 / 8) false)
        (Tree.split
          (Tree.split
            (Tree.witness (23 / 192) false)
            (Tree.witness (-55 / 192) true))
          (Tree.witness (23 / 192) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (23 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-55 / 192) true)
                (Tree.witness (96 / 23) true))
              (Tree.witness (23 / 192) false)))
          (Tree.witness (23 / 192) false))
        (Tree.split
          (Tree.split
            (Tree.witness (1 / 8) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-9 / 32) true)
                  (Tree.witness (-32 / 23) false))
                (Tree.split
                  (Tree.witness (192 / 47) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 139) false)
                      (Tree.witness (192 / 47) true))
                    (Tree.witness (-32 / 23) false))))
              (Tree.split
                (Tree.witness (1 / 8) false)
                (Tree.split
                  (Tree.witness (23 / 192) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-133 / 192) true)
                      (Tree.split
                        (Tree.witness (192 / 47) true)
                        (Tree.witness (-11 / 16) true)))
                    (Tree.witness (23 / 192) false))))))
          (Tree.split
            (Tree.witness (11 / 96) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-9 / 32) true)
                (Tree.split
                  (Tree.witness (23 / 192) false)
                  (Tree.witness (-32 / 23) false)))
              (Tree.witness (11 / 96) false)))))))

private theorem cover5LLRRRRRRRLRRLRRLLRRRRLLLRRLLRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (29 / 32), (15 / 16), (7 / 16), (15 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (29 / 32), (15 / 16), (7 / 16), (15 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRRLRRLLRRRRLLLRRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRRLRRLLRRRRLLLRRLLRRTree : Tree :=
  (Tree.split
    (Tree.witness (-7 / 24) true)
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.witness (-7 / 24) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-55 / 192) true)
              (Tree.split
                (Tree.witness (-19 / 64) true)
                (Tree.witness (4) true)))
            (Tree.witness (-29 / 96) true))
          (Tree.witness (-55 / 192) true)))))

private theorem cover5LLRRRRRRRLRRLRRLLRRRRLLLRRLLRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (29 / 32), (15 / 16), (15 / 32), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (29 / 32), (15 / 16), (15 / 32), (1 / 2)⟩ : Box) 0 cover5LLRRRRRRRLRRLRRLLRRRRLLLRRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRRLRRLLRRRRLLLRRLLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (29 / 32), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (29 / 32), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (29 / 32), (15 / 16), (7 / 16), (15 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (29 / 32), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (29 / 32), (15 / 16), (15 / 32), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (29 / 32), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRRLRRLLRRRRLLLRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRLLRRRRLLLRRLLRR)


private theorem cover5LLRRRRRRRLRRLRRLLRRRRLLLRRLL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) 3 = (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (7 / 8), (29 / 32), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) 3 = (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (29 / 32), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRRLRRLLRRRRLLLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRLLRRRRLLLRRLLR)

private def cover5LLRRRRRRRLRRLRRLLRRRRLLLRRLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-48 / 35) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 47) false)
            (Tree.split
              (Tree.witness (-48 / 35) false)
              (Tree.split
                (Tree.witness (-192 / 139) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-131 / 192) true)
                      (Tree.witness (-55 / 192) true))
                    (Tree.witness (-32 / 23) false))
                  (Tree.witness (-65 / 96) true)))))
          (Tree.witness (-192 / 139) false))
        (Tree.witness (-64 / 47) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-133 / 192) true)
            (Tree.split
              (Tree.witness (-192 / 139) false)
              (Tree.witness (-65 / 96) true)))
          (Tree.split
            (Tree.witness (-133 / 192) true)
            (Tree.split
              (Tree.witness (-192 / 139) false)
              (Tree.split
                (Tree.witness (-32 / 23) false)
                (Tree.witness (-133 / 192) true)))))
        (Tree.witness (-131 / 192) true))))

private theorem cover5LLRRRRRRRLRRLRRLLRRRRLLLRRLRLL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (7 / 8), (29 / 32), (7 / 16), (15 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (7 / 8), (29 / 32), (7 / 16), (15 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRRLRRLLRRRRLLLRRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRRLRRLLRRRRLLLRRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-29 / 96) true)
        (Tree.witness (-48 / 35) false))
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 47) true)
          (Tree.split
            (Tree.witness (-192 / 139) false)
            (Tree.witness (-29 / 96) true)))
        (Tree.witness (-48 / 35) false)))
    (Tree.split
      (Tree.split
        (Tree.witness (-19 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 35) false)
            (Tree.witness (-59 / 192) true))
          (Tree.split
            (Tree.witness (-48 / 35) false)
            (Tree.witness (-59 / 192) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-55 / 192) true)
                  (Tree.witness (-192 / 139) false))
                (Tree.witness (96 / 23) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 47) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-55 / 192) true)
                        (Tree.split
                          (Tree.witness (-19 / 64) true)
                          (Tree.witness (-65 / 96) true)))
                      (Tree.witness (-29 / 96) true)))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-65 / 96) true)
                      (Tree.witness (-19 / 64) true))
                    (Tree.split
                      (Tree.witness (-43 / 64) true)
                      (Tree.witness (-19 / 64) true))))
                (Tree.witness (192 / 47) true)))
            (Tree.witness (192 / 47) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-7 / 24) true)
                  (Tree.witness (-192 / 139) false))
                (Tree.witness (4) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-55 / 192) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 139) false)
                      (Tree.witness (-19 / 64) true))
                    (Tree.witness (-32 / 23) false)))
                (Tree.split
                  (Tree.witness (192 / 47) true)
                  (Tree.split
                    (Tree.witness (4) true)
                    (Tree.split
                      (Tree.witness (-11 / 16) true)
                      (Tree.witness (4) true))))))
            (Tree.witness (-19 / 64) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 139) false)
            (Tree.split
              (Tree.witness (-32 / 23) false)
              (Tree.split
                (Tree.witness (-19 / 64) true)
                (Tree.witness (4) true))))
          (Tree.split
            (Tree.witness (-192 / 139) false)
            (Tree.split
              (Tree.witness (-32 / 23) false)
              (Tree.split
                (Tree.witness (-29 / 96) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 47) true)
                    (Tree.witness (-55 / 192) true))
                  (Tree.witness (-192 / 139) false)))))))))

private theorem cover5LLRRRRRRRLRRLRRLLRRRRLLLRRLRLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (7 / 8), (29 / 32), (15 / 32), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (7 / 8), (29 / 32), (15 / 32), (1 / 2)⟩ : Box) 0 cover5LLRRRRRRRLRRLRRLLRRRRLLLRRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRRLRRLLRRRRLLLRRLRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (7 / 8), (29 / 32), (7 / 16), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (7 / 8), (29 / 32), (7 / 16), (1 / 2)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (7 / 8), (29 / 32), (7 / 16), (15 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (7 / 8), (29 / 32), (7 / 16), (1 / 2)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (7 / 8), (29 / 32), (15 / 32), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (7 / 8), (29 / 32), (7 / 16), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRRLRRLLRRRRLLLRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRLLRRRRLLLRRLRLR)

private def cover5LLRRRRRRRLRRLRRLLRRRRLLLRRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (-32 / 23) false)
    (Tree.split
      (Tree.split
        (Tree.witness (-19 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 139) false)
              (Tree.witness (-29 / 96) true))
            (Tree.split
              (Tree.witness (-192 / 139) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-48 / 35) false)))
      (Tree.split
        (Tree.witness (-7 / 24) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-7 / 24) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 47) true)
                      (Tree.witness (-192 / 137) false))
                    (Tree.witness (-192 / 139) false)))
                (Tree.split
                  (Tree.witness (-55 / 192) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (4) true)
                          (Tree.witness (-131 / 192) true))
                        (Tree.witness (-7 / 24) true))
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-32 / 23) false)
                          (Tree.split
                            (Tree.witness (-55 / 192) true)
                            (Tree.witness (-11 / 16) true)))
                        (Tree.witness (-7 / 24) true)))
                    (Tree.witness (-192 / 137) false))))
              (Tree.witness (-19 / 64) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-32 / 23) false)
                (Tree.split
                  (Tree.witness (-7 / 24) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-9 / 32) true)
                          (Tree.witness (23 / 192) false))
                        (Tree.witness (-19 / 64) true))
                      (Tree.witness (-9 / 32) true))
                    (Tree.witness (-32 / 23) false))))
              (Tree.witness (-29 / 96) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 139) false)
              (Tree.split
                (Tree.witness (-192 / 139) false)
                (Tree.split
                  (Tree.witness (-29 / 96) true)
                  (Tree.split
                    (Tree.witness (-7 / 24) true)
                    (Tree.witness (-192 / 139) false)))))
            (Tree.witness (-192 / 137) false))))))

private theorem cover5LLRRRRRRRLRRLRRLLRRRRLLLRRLRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (29 / 32), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (29 / 32), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) 4 cover5LLRRRRRRRLRRLRRLLRRRRLLLRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRRLRRLLRRRRLLLRRLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) 3 = (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (7 / 8), (29 / 32), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) 3 = (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (29 / 32), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRRLRRLLRRRRLLLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRLLRRRRLLLRRLRR)


private theorem cover5LLRRRRRRRLRRLRRLLRRRRLLLRRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) 2 = (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) 2 = (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRRLRRLLRRRRLLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRLLRRRRLLLRRLR)

private def cover5LLRRRRRRRLRRLRRLLRRRRLLLRRRLTree : Tree :=
  (Tree.split
    (Tree.witness (192 / 47) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 23) true)
            (Tree.split
              (Tree.witness (192 / 47) true)
              (Tree.split
                (Tree.witness (-192 / 139) false)
                (Tree.witness (192 / 47) true))))
          (Tree.witness (64 / 15) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 23) true)
              (Tree.witness (1 / 8) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-133 / 192) true)
                (Tree.witness (192 / 47) true))
              (Tree.split
                (Tree.witness (-133 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (96 / 23) true)
                      (Tree.witness (-192 / 137) false))
                    (Tree.witness (96 / 23) true))
                  (Tree.witness (23 / 192) false)))))
          (Tree.witness (96 / 23) true)))
      (Tree.witness (192 / 47) true)))

private theorem cover5LLRRRRRRRLRRLRRLLRRRRLLLRRRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-7 / 32), (-3 / 16), (5 / 8), (21 / 32), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-7 / 32), (-3 / 16), (5 / 8), (21 / 32), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) 3 cover5LLRRRRRRRLRRLRRLLRRRRLLLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRRLRRLLRRRRLLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-32 / 23) false)
        (Tree.witness (-11 / 16) true))
      (Tree.split
        (Tree.witness (192 / 47) true)
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 23) true)
            (Tree.split
              (Tree.witness (192 / 47) true)
              (Tree.split
                (Tree.witness (-65 / 96) true)
                (Tree.witness (192 / 47) true))))
          (Tree.witness (64 / 15) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 139) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-11 / 16) true)
              (Tree.split
                (Tree.witness (-17 / 24) true)
                (Tree.split
                  (Tree.witness (-192 / 139) false)
                  (Tree.witness (-67 / 96) true))))
            (Tree.witness (-45 / 64) true))
          (Tree.witness (-17 / 24) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 23) true)
              (Tree.split
                (Tree.witness (-32 / 23) false)
                (Tree.witness (192 / 47) true)))
            (Tree.witness (-192 / 139) false))
          (Tree.witness (96 / 23) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 47) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 47) true)
                      (Tree.witness (-131 / 192) true))
                    (Tree.witness (-11 / 16) true)))
                (Tree.witness (192 / 47) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 47) true)
                      (Tree.witness (-192 / 139) false))
                    (Tree.witness (192 / 47) true))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (192 / 47) true)
                        (Tree.split
                          (Tree.witness (1 / 8) false)
                          (Tree.witness (192 / 47) true)))
                      (Tree.witness (-192 / 137) false))
                    (Tree.witness (192 / 47) true)))
                (Tree.witness (4) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-32 / 23) false)
                (Tree.split
                  (Tree.witness (-32 / 23) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 47) true)
                      (Tree.witness (-32 / 23) false))
                    (Tree.witness (192 / 47) true))))
              (Tree.split
                (Tree.witness (-192 / 139) false)
                (Tree.split
                  (Tree.witness (-32 / 23) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-32 / 23) false)
                          (Tree.witness (-7 / 24) true))
                        (Tree.witness (-192 / 137) false))
                      (Tree.witness (-192 / 139) false))
                    (Tree.witness (4) true))))))
          (Tree.witness (192 / 47) true)))))

private theorem cover5LLRRRRRRRLRRLRRLLRRRRLLLRRRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-7 / 32), (-3 / 16), (21 / 32), (11 / 16), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-7 / 32), (-3 / 16), (21 / 32), (11 / 16), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) 3 cover5LLRRRRRRRLRRLRRLLRRRRLLLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRRLRRLLRRRRLLLRRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-7 / 32), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-7 / 32), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) 2 = (⟨(-5 / 32), (-1 / 8), (-7 / 32), (-3 / 16), (5 / 8), (21 / 32), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-7 / 32), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) 2 = (⟨(-5 / 32), (-1 / 8), (-7 / 32), (-3 / 16), (21 / 32), (11 / 16), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-7 / 32), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRRLRRLLRRRRLLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRLLRRRRLLLRRRR)


private theorem cover5LLRRRRRRRLRRLRRLLRRRRLLLRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) 1 = (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) 1 = (⟨(-5 / 32), (-1 / 8), (-7 / 32), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRRLRRLLRRRRLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRLLRRRRLLLRRR)


private theorem cover5LLRRRRRRRLRRLRRLLRRRRLLLR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) 0 = (⟨(-3 / 16), (-5 / 32), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) 0 = (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRRLRRLLRRRRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRLLRRRRLLLRR)


private theorem cover5LLRRRRRRRLRRLRRLLRRRRLLL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (3 / 8), (1 / 2)⟩ : Box) 4 = (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (3 / 8), (1 / 2)⟩ : Box) 4 = (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (3 / 8), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRRLRRLLRRRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRLLRRRRLLLR)

private def cover5LLRRRRRRRLRRLRRLLRRRRLLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-48 / 35) false)
    (Tree.split
      (Tree.split
        (Tree.witness (11 / 96) false)
        (Tree.witness (-64 / 47) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-137 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (23 / 192) false)
                (Tree.split
                  (Tree.witness (23 / 192) false)
                  (Tree.witness (-17 / 24) true)))
              (Tree.witness (-133 / 192) true)))
          (Tree.witness (7 / 64) false))
        (Tree.witness (-67 / 96) true))))

private theorem cover5LLRRRRRRRLRRLRRLLRRRRLLRL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (15 / 16), (1), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (15 / 16), (1), (3 / 8), (7 / 16)⟩ : Box) 0 cover5LLRRRRRRRLRRLRRLLRRRRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRRLRRLLRRRRLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 35) false)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-48 / 35) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-64 / 47) false))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.witness (-48 / 35) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-32 / 23) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 23) true)
                  (Tree.split
                    (Tree.witness (-192 / 139) false)
                    (Tree.witness (96 / 23) true)))
                (Tree.witness (-48 / 35) false))
              (Tree.witness (96 / 23) true)))
          (Tree.witness (192 / 47) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 139) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (1 / 8) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (1 / 8) false))
                (Tree.witness (-48 / 35) false))
              (Tree.split
                (Tree.witness (192 / 47) true)
                (Tree.witness (-192 / 139) false))))
          (Tree.witness (48 / 31) false)))
      (Tree.witness (-32 / 23) false)))

private theorem cover5LLRRRRRRRLRRLRRLLRRRRLLRRL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (15 / 16), (1), (7 / 16), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (15 / 16), (1), (7 / 16), (1 / 2)⟩ : Box) 1 cover5LLRRRRRRRLRRLRRLLRRRRLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRRLRRLLRRRRLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (23 / 192) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (23 / 192) false))
              (Tree.witness (-32 / 23) false)))
          (Tree.witness (11 / 96) false))
        (Tree.witness (-7 / 24) true))
      (Tree.split
        (Tree.witness (11 / 96) false)
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 139) false)
        (Tree.split
          (Tree.witness (-192 / 137) false)
          (Tree.split
            (Tree.witness (-19 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-9 / 32) true)
                    (Tree.split
                      (Tree.witness (-7 / 24) true)
                      (Tree.split
                        (Tree.witness (-55 / 192) true)
                        (Tree.witness (-32 / 23) false))))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-55 / 192) true))
              (Tree.witness (-32 / 23) false)))))
      (Tree.split
        (Tree.witness (-192 / 139) false)
        (Tree.split
          (Tree.witness (-55 / 192) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-32 / 23) false)))))))

private theorem cover5LLRRRRRRRLRRLRRLLRRRRLLRRRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (11 / 16), (15 / 16), (1), (7 / 16), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (11 / 16), (15 / 16), (1), (7 / 16), (1 / 2)⟩ : Box) 2 cover5LLRRRRRRRLRRLRRLLRRRRLLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRRLRRLLRRRRLLRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 8) false)
                (Tree.witness (96 / 23) true))
              (Tree.witness (1 / 8) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 139) false)
                (Tree.split
                  (Tree.witness (-192 / 139) false)
                  (Tree.split
                    (Tree.witness (-192 / 137) false)
                    (Tree.witness (96 / 23) true))))
              (Tree.witness (-192 / 137) false)))
          (Tree.split
            (Tree.witness (96 / 23) true)
            (Tree.split
              (Tree.witness (96 / 23) true)
              (Tree.split
                (Tree.witness (-32 / 23) false)
                (Tree.witness (96 / 23) true)))))
        (Tree.split
          (Tree.witness (23 / 192) false)
          (Tree.split
            (Tree.witness (23 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-137 / 192) true)
                (Tree.witness (96 / 23) true))
              (Tree.witness (11 / 96) false)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-9 / 32) true)
            (Tree.split
              (Tree.witness (192 / 47) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (4) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (192 / 47) true)))
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.witness (96 / 23) true))
        (Tree.split
          (Tree.split
            (Tree.witness (4) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (4) true)
                  (Tree.witness (1 / 8) false))
                (Tree.witness (-55 / 192) true))
              (Tree.split
                (Tree.witness (1 / 8) false)
                (Tree.witness (-7 / 24) true))))
          (Tree.witness (96 / 23) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (23 / 192) false)
          (Tree.split
            (Tree.witness (23 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (11 / 96) false)
                (Tree.witness (192 / 47) true))
              (Tree.witness (23 / 192) false))))
        (Tree.witness (7 / 64) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-9 / 32) true)
          (Tree.witness (192 / 47) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (11 / 96) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-9 / 32) true)))
          (Tree.split
            (Tree.witness (192 / 47) true)
            (Tree.split
              (Tree.witness (192 / 47) true)
              (Tree.witness (23 / 192) false)))))))

private theorem cover5LLRRRRRRRLRRLRRLLRRRRLLRRRRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-7 / 32), (-3 / 16), (5 / 8), (21 / 32), (15 / 16), (1), (7 / 16), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-7 / 32), (-3 / 16), (5 / 8), (21 / 32), (15 / 16), (1), (7 / 16), (1 / 2)⟩ : Box) 3 cover5LLRRRRRRRLRRLRRLLRRRRLLRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRRLRRLLRRRRLLRRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-192 / 139) false)
      (Tree.split
        (Tree.witness (-192 / 137) false)
        (Tree.witness (-45 / 64) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 139) false)
              (Tree.witness (4) true))
            (Tree.split
              (Tree.witness (-192 / 139) false)
              (Tree.witness (-55 / 192) true)))
          (Tree.witness (-192 / 139) false))
        (Tree.split
          (Tree.witness (192 / 47) true)
          (Tree.witness (-192 / 139) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 137) false)
                  (Tree.split
                    (Tree.witness (192 / 47) true)
                    (Tree.witness (-192 / 139) false)))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (11 / 96) false)
                        (Tree.witness (-9 / 32) true))
                      (Tree.witness (11 / 96) false))
                    (Tree.witness (-32 / 23) false))
                  (Tree.split
                    (Tree.witness (4) true)
                    (Tree.witness (-133 / 192) true))))
              (Tree.split
                (Tree.split
                  (Tree.witness (-7 / 24) true)
                  (Tree.witness (192 / 47) true))
                (Tree.split
                  (Tree.witness (-7 / 24) true)
                  (Tree.witness (192 / 47) true))))
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 137) false)
                (Tree.witness (23 / 192) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-19 / 64) true)
                  (Tree.witness (4) true))
                (Tree.split
                  (Tree.witness (-7 / 24) true)
                  (Tree.split
                    (Tree.witness (-55 / 192) true)
                    (Tree.split
                      (Tree.witness (4) true)
                      (Tree.split
                        (Tree.witness (23 / 192) false)
                        (Tree.witness (-7 / 24) true))))))))
          (Tree.witness (-24 / 17) false))
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 47) true)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 47) true)
                (Tree.witness (-133 / 192) true))
              (Tree.witness (192 / 47) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-67 / 96) true)
              (Tree.witness (192 / 47) true))
            (Tree.split
              (Tree.witness (-67 / 96) true)
              (Tree.split
                (Tree.witness (-32 / 23) false)
                (Tree.split
                  (Tree.witness (-24 / 17) false)
                  (Tree.witness (-67 / 96) true)))))))))

private theorem cover5LLRRRRRRRLRRLRRLLRRRRLLRRRRRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-7 / 32), (-3 / 16), (21 / 32), (11 / 16), (15 / 16), (31 / 32), (7 / 16), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-7 / 32), (-3 / 16), (21 / 32), (11 / 16), (15 / 16), (31 / 32), (7 / 16), (1 / 2)⟩ : Box) 4 cover5LLRRRRRRRLRRLRRLLRRRRLLRRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRRLRRLLRRRRLLRRRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (-192 / 137) false)
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 137) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-32 / 23) false)
              (Tree.witness (192 / 47) true))
            (Tree.split
              (Tree.witness (-32 / 23) false)
              (Tree.witness (4) true)))
          (Tree.witness (-192 / 139) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (23 / 192) false)
              (Tree.witness (-55 / 192) true))
            (Tree.split
              (Tree.witness (7 / 64) false)
              (Tree.witness (-7 / 24) true)))
          (Tree.witness (-192 / 137) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 137) false)
                  (Tree.witness (192 / 47) true))
                (Tree.witness (11 / 96) false))
              (Tree.witness (4) true))
            (Tree.split
              (Tree.witness (11 / 96) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-55 / 192) true)
                    (Tree.witness (-192 / 137) false))
                  (Tree.witness (192 / 47) true))
                (Tree.witness (11 / 96) false))))
          (Tree.witness (-24 / 17) false)))))

private theorem cover5LLRRRRRRRLRRLRRLLRRRRLLRRRRRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-7 / 32), (-3 / 16), (21 / 32), (11 / 16), (31 / 32), (1), (7 / 16), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-7 / 32), (-3 / 16), (21 / 32), (11 / 16), (31 / 32), (1), (7 / 16), (1 / 2)⟩ : Box) 4 cover5LLRRRRRRRLRRLRRLLRRRRLLRRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRRLRRLLRRRRLLRRRRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-7 / 32), (-3 / 16), (21 / 32), (11 / 16), (15 / 16), (1), (7 / 16), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-7 / 32), (-3 / 16), (21 / 32), (11 / 16), (15 / 16), (1), (7 / 16), (1 / 2)⟩ : Box) 3 = (⟨(-5 / 32), (-1 / 8), (-7 / 32), (-3 / 16), (21 / 32), (11 / 16), (15 / 16), (31 / 32), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-7 / 32), (-3 / 16), (21 / 32), (11 / 16), (15 / 16), (1), (7 / 16), (1 / 2)⟩ : Box) 3 = (⟨(-5 / 32), (-1 / 8), (-7 / 32), (-3 / 16), (21 / 32), (11 / 16), (31 / 32), (1), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-7 / 32), (-3 / 16), (21 / 32), (11 / 16), (15 / 16), (1), (7 / 16), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRRLRRLLRRRRLLRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRLLRRRRLLRRRRRR)


private theorem cover5LLRRRRRRRLRRLRRLLRRRRLLRRRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-7 / 32), (-3 / 16), (5 / 8), (11 / 16), (15 / 16), (1), (7 / 16), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-7 / 32), (-3 / 16), (5 / 8), (11 / 16), (15 / 16), (1), (7 / 16), (1 / 2)⟩ : Box) 2 = (⟨(-5 / 32), (-1 / 8), (-7 / 32), (-3 / 16), (5 / 8), (21 / 32), (15 / 16), (1), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-7 / 32), (-3 / 16), (5 / 8), (11 / 16), (15 / 16), (1), (7 / 16), (1 / 2)⟩ : Box) 2 = (⟨(-5 / 32), (-1 / 8), (-7 / 32), (-3 / 16), (21 / 32), (11 / 16), (15 / 16), (1), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-7 / 32), (-3 / 16), (5 / 8), (11 / 16), (15 / 16), (1), (7 / 16), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRRLRRLLRRRRLLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRLLRRRRLLRRRRR)


private theorem cover5LLRRRRRRRLRRLRRLLRRRRLLRRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (15 / 16), (1), (7 / 16), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (15 / 16), (1), (7 / 16), (1 / 2)⟩ : Box) 1 = (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (11 / 16), (15 / 16), (1), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (15 / 16), (1), (7 / 16), (1 / 2)⟩ : Box) 1 = (⟨(-5 / 32), (-1 / 8), (-7 / 32), (-3 / 16), (5 / 8), (11 / 16), (15 / 16), (1), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (15 / 16), (1), (7 / 16), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRRLRRLLRRRRLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRLLRRRRLLRRRR)


private theorem cover5LLRRRRRRRLRRLRRLLRRRRLLRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (15 / 16), (1), (7 / 16), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (15 / 16), (1), (7 / 16), (1 / 2)⟩ : Box) 0 = (⟨(-3 / 16), (-5 / 32), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (15 / 16), (1), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (15 / 16), (1), (7 / 16), (1 / 2)⟩ : Box) 0 = (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (15 / 16), (1), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (15 / 16), (1), (7 / 16), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRRLRRLLRRRRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRLLRRRRLLRRR)


private theorem cover5LLRRRRRRRLRRLRRLLRRRRLLR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (15 / 16), (1), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (15 / 16), (1), (3 / 8), (1 / 2)⟩ : Box) 4 = (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (15 / 16), (1), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (15 / 16), (1), (3 / 8), (1 / 2)⟩ : Box) 4 = (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (15 / 16), (1), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (15 / 16), (1), (3 / 8), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRRLRRLLRRRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRLLRRRRLLRR)


private theorem cover5LLRRRRRRRLRRLRRLLRRRRLL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) 3 = (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) 3 = (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (15 / 16), (1), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRRLRRLLRRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRLLRRRRLLR)

private def cover5LLRRRRRRRLRRLRRLLRRRRLRTree : Tree :=
  (Tree.witness (-32 / 23) false)

private theorem cover5LLRRRRRRRLRRLRRLLRRRRLR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) 3 cover5LLRRRRRRRLRRLRRLLRRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRRLRRLLRRRRL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (3 / 4), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (3 / 4), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) 2 = (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (3 / 4), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) 2 = (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (3 / 4), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRRLRRLLRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRLLRRRRLR)

public theorem cover5LLRRRRRRRLRRLRRLLRRRRL_checked : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (3 / 4), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) := cover5LLRRRRRRRLRRLRRLLRRRRL

end CFM.Six.PhaseCover
