module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover1LLRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192 / 61) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 9) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1) false)
                        (Tree.witness (24 / 7) false))
                      (Tree.witness (-109 / 192) true))
                    (Tree.witness (-9 / 16) true))
                  (Tree.split
                    (Tree.witness (192 / 59) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-109 / 192) true)
                        (Tree.witness (192 / 59) false))
                      (Tree.witness (3) false)))))
              (Tree.witness (64 / 19) false))
            (Tree.split
              (Tree.split
                (Tree.witness (24 / 7) false)
                (Tree.split
                  (Tree.witness (-19 / 32) true)
                  (Tree.witness (192 / 65) false)))
              (Tree.witness (192 / 59) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 19) false)
                (Tree.split
                  (Tree.witness (-113 / 192) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-115 / 192) true)
                        (Tree.witness (64 / 21) false))
                      (Tree.witness (-19 / 32) true))
                    (Tree.witness (-115 / 192) true))))
              (Tree.split
                (Tree.witness (192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (64 / 21) false)
                    (Tree.split
                      (Tree.witness (101 / 192) false)
                      (Tree.witness (-55 / 96) true)))
                  (Tree.witness (96 / 31) false))))
            (Tree.split
              (Tree.split
                (Tree.witness (16 / 5) false)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.split
                (Tree.witness (-192 / 7) true)
                (Tree.split
                  (Tree.witness (-109 / 192) true)
                  (Tree.witness (64 / 21) false))))))
        (Tree.split
          (Tree.witness (64 / 23) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (39 / 64) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-192 / 169) false)
                        (Tree.witness (3) false))
                      (Tree.witness (192 / 67) false))
                    (Tree.split
                      (Tree.witness (29 / 48) false)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (192 / 65) false))))
                  (Tree.witness (37 / 64) false)))
              (Tree.witness (192 / 67) false))
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 65) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 11) false)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (192 / 73) false)))
              (Tree.witness (32 / 11) false))))))
    (Tree.witness (96 / 35) false))

private theorem cover1LLRLLLL : Exterior true true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 cover1LLRLLLLTree (by decide +kernel)

private def cover1LLRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-16) true)
        (Tree.witness (96 / 35) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-24) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-192 / 7) true))
            (Tree.witness (-96) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-64) true))
            (Tree.witness (-37 / 64) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 35) false)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 7) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (96 / 37) false)))
              (Tree.witness (192 / 5) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 17) false)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (96 / 37) false)))
              (Tree.witness (48 / 17) false))
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 13) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (24) true))))))
    (Tree.witness (192 / 7) true))

private theorem cover1LLRLLLR : Exterior true true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 cover1LLRLLLRTree (by decide +kernel)


private theorem cover1LLRLLL : Exterior true true false (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover1LLRLLLL) (hr.symm ▸ cover1LLRLLLR)

private def cover1LLRLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (24 / 7) false)
      (Tree.witness (192 / 67) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-7 / 12) true)
                (Tree.witness (16 / 5) false))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.split
              (Tree.witness (24 / 7) false)
              (Tree.split
                (Tree.witness (-7 / 12) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (97 / 192) false)
                    (Tree.witness (-7 / 12) true))
                  (Tree.witness (-60607241 / 100000000) true)))))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (64 / 19) false)
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (24 / 7) false)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (113 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (9 / 16) false)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (13 / 24) false)))
            (Tree.witness (192 / 71) false))
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 17) false)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (115 / 192) false)))
            (Tree.witness (64 / 23) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (115 / 192) false)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (103 / 192) false)))
            (Tree.split
              (Tree.witness (3) false)
              (Tree.witness (97 / 192) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 71) false)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (192 / 71) false))))))

private theorem cover1LLRLLRLL : Exterior true true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 cover1LLRLLRLLTree (by decide +kernel)

private def cover1LLRLLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (96 / 31) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192) true)
              (Tree.split
                (Tree.witness (19 / 48) false)
                (Tree.witness (32 / 11) false)))
            (Tree.split
              (Tree.witness (-96) true)
              (Tree.split
                (Tree.witness (65 / 192) false)
                (Tree.witness (96 / 35) false))))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 5) true)
              (Tree.split
                (Tree.witness (-109 / 192) true)
                (Tree.witness (192 / 65) false)))
            (Tree.witness (192) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 19) false)
              (Tree.witness (79 / 192) false))
            (Tree.split
              (Tree.witness (192 / 61) false)
              (Tree.witness (21 / 64) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 59) false)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.split
              (Tree.witness (192) true)
              (Tree.split
                (Tree.witness (-19 / 32) true)
                (Tree.witness (64 / 23) false))))))
      (Tree.witness (96 / 35) false)))

private theorem cover1LLRLLRLR : Exterior true true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) 3 cover1LLRLLRLRTree (by decide +kernel)


private theorem cover1LLRLLRL : Exterior true true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover1LLRLLRLL) (hr.symm ▸ cover1LLRLLRLR)

private def cover1LLRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-48) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-64) true))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 67) false)
            (Tree.split
              (Tree.witness (43 / 64) false)
              (Tree.witness (-192) true)))
          (Tree.split
            (Tree.witness (48 / 17) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (125 / 192) false))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (48 / 17) false)))))
      (Tree.split
        (Tree.witness (-115 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (29 / 48) false))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (192 / 71) false))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (192 / 5) true)
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (32 / 11) false)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (-60607241 / 100000000) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 7) true)
        (Tree.witness (48 / 17) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-96) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (48) true))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.witness (12) true)
          (Tree.split
            (Tree.witness (96 / 35) false)
            (Tree.witness (192 / 17) true))))))

private theorem cover1LLRLLRR : Exterior true true false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true true false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 cover1LLRLLRRTree (by decide +kernel)


private theorem cover1LLRLLR : Exterior true true false (⟨(-1 / 2), (0), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1 / 2), (0), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover1LLRLLRL) (hr.symm ▸ cover1LLRLLRR)


private theorem cover1LLRLL : Exterior true true false (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(-1 / 2), (0), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover1LLRLLL) (hr.symm ▸ cover1LLRLLR)

private def cover1LLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (39 / 64) false)
        (Tree.split
          (Tree.split
            (Tree.witness (48 / 17) false)
            (Tree.witness (37 / 64) false))
          (Tree.witness (16 / 7) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (31 / 48) false)
          (Tree.split
            (Tree.witness (64 / 29) false)
            (Tree.witness (107 / 192) false)))
        (Tree.witness (24 / 11) false)))
    (Tree.split
      (Tree.split
        (Tree.witness (7 / 12) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (121 / 192) false)
              (Tree.witness (96 / 37) false))
            (Tree.witness (101 / 192) false))
          (Tree.split
            (Tree.witness (64 / 27) false)
            (Tree.witness (91 / 192) false))))
      (Tree.split
        (Tree.split
          (Tree.witness (5 / 8) false)
          (Tree.split
            (Tree.split
              (Tree.witness (7 / 12) false)
              (Tree.split
                (Tree.witness (55 / 96) false)
                (Tree.split
                  (Tree.witness (19 / 32) false)
                  (Tree.witness (64 / 29) false))))
            (Tree.witness (17 / 32) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 77) false)
              (Tree.split
                (Tree.witness (8 / 3) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (11 / 16) false)
                    (Tree.witness (31 / 48) false))
                  (Tree.witness (192 / 77) false))))
            (Tree.witness (7 / 12) false))
          (Tree.witness (48 / 23) false)))))

private theorem cover1LLRLR : Exterior true true false (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true true false (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 0 cover1LLRLRTree (by decide +kernel)


private theorem cover1LLRL : Exterior true true false (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover1LLRLL) (hr.symm ▸ cover1LLRLR)

public theorem cover1LLRL_checked : Exterior true true false (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0), (-1), (1)⟩ : Box) := cover1LLRL
private def cover5LLRRRRRLRLRLRLLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-192 / 155) false))
      (Tree.split
        (Tree.witness (1 / 6) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (15679283 / 100000000) false))))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRLRLRLRLLLLRLL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (0), (1 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (0), (1 / 8)⟩ : Box) 0 cover5LLRRRRRLRLRLRLLLLRLLTree (by decide +kernel)

public theorem cover5LLRRRRRLRLRLRLLLLRLL_checked : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (0), (1 / 8)⟩ : Box) := cover5LLRRRRRLRLRLRLLLLRLL
private def cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRLTree : Tree :=
  (Tree.split
    (Tree.witness (96 / 19) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (64 / 13) true)
              (Tree.split
                (Tree.witness (31 / 192) false)
                (Tree.witness (64 / 13) true))))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.witness (31 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (64 / 13) true))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (64 / 13) true)))
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRL : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (7 / 16), (15 / 32), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (7 / 16), (15 / 32), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) 3 cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (96 / 19) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 51) false)
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 19) true)
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.witness (96 / 19) true)))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (64 / 13) true))
        (Tree.witness (-24 / 19) false)))
    (Tree.witness (64 / 13) true))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRLLL : Exterior false true false (⟨(-7 / 32), (-13 / 64), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-13 / 64), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) 1 cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRLLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 19) true)
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 13) true)
                (Tree.split
                  (Tree.witness (-115 / 192) true)
                  (Tree.witness (-24 / 19) false)))
              (Tree.witness (64 / 13) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-115 / 192) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.witness (64 / 13) true)
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (64 / 13) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (64 / 13) true)
                      (Tree.witness (-29 / 48) true))
                    (Tree.witness (25000000 / 5300587) true))))
              (Tree.witness (25000000 / 5300587) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 19) true)
                (Tree.witness (-24 / 19) false))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 13) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 13) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (64 / 13) true)))
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-50000000 / 38852541) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (64 / 13) true))
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (64 / 13) true)
                          (Tree.witness (-96 / 37) true))
                        (Tree.witness (64 / 13) true))
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-115 / 192) true)
                            (Tree.split
                              (Tree.witness (-60607241 / 100000000) true)
                              (Tree.witness (64 / 13) true)))
                          (Tree.witness (-60607241 / 100000000) true))
                        (Tree.witness (-60607241 / 100000000) true)))))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))))))
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.witness (-115 / 192) true)))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRLLR : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) 1 cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRLL : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) 0 = (⟨(-7 / 32), (-13 / 64), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) 0 = (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRLLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRLLR)

private def cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (64 / 13) true)
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (64 / 13) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-192 / 73) true))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 13) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-192 / 73) true)
                        (Tree.witness (-19 / 32) true))
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-192 / 73) true)
                        (Tree.split
                          (Tree.witness (-50000000 / 18699419) true)
                          (Tree.witness (-29 / 48) true)))
                      (Tree.split
                        (Tree.witness (-192 / 73) true)
                        (Tree.split
                          (Tree.witness (-50000000 / 18699419) true)
                          (Tree.witness (25000000 / 5300587) true))))))
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (25000000 / 5300587) true))))
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRLR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 0 cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRL : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (3 / 16), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (3 / 16), (1 / 4)⟩ : Box) 4 = (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (3 / 16), (1 / 4)⟩ : Box) 4 = (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (3 / 16), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRLR)

private def cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.witness (-24 / 19) false)
              (Tree.split
                (Tree.witness (96 / 19) true)
                (Tree.witness (-50000000 / 38852541) false))))
          (Tree.split
            (Tree.witness (64 / 13) true)
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (64 / 13) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (64 / 13) true))))
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.split
          (Tree.witness (-24 / 19) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-192 / 151) false))
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.witness (64 / 13) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (31 / 192) false)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (24 / 5) true)))
                (Tree.witness (-24 / 19) false))
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-192 / 151) false))))))
      (Tree.witness (-50000000 / 38852541) false))
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (-192 / 151) false)
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (-50000000 / 38852541) false)))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRLL : Exterior false true false (⟨(-7 / 32), (-13 / 64), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (3 / 16), (7 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-13 / 64), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (3 / 16), (7 / 32)⟩ : Box) 1 cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-24 / 19) false))
          (Tree.split
            (Tree.witness (31 / 192) false)
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 13) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 151) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (64 / 13) true)
                      (Tree.witness (-24 / 19) false))
                    (Tree.witness (64 / 13) true)))
                (Tree.witness (64 / 13) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-24 / 19) false)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.split
                  (Tree.witness (64 / 13) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (64 / 13) true)
                      (Tree.witness (-192 / 73) true))
                    (Tree.witness (25000000 / 5300587) true))))))
          (Tree.witness (64 / 13) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 13) true)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.split
                (Tree.witness (31 / 192) false)
                (Tree.split
                  (Tree.witness (64 / 13) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.split
                        (Tree.witness (64 / 13) true)
                        (Tree.witness (15679283 / 100000000) false)))
                    (Tree.witness (25000000 / 5300587) true))))
              (Tree.witness (31 / 192) false)))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (64 / 13) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (25000000 / 5300587) true)))))))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 73) true)
                    (Tree.witness (24 / 5) true))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.split
            (Tree.witness (31 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRLRLL : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (15 / 32), (31 / 64), (17 / 32), (9 / 16), (3 / 16), (7 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (15 / 32), (31 / 64), (17 / 32), (9 / 16), (3 / 16), (7 / 32)⟩ : Box) 3 cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRLRLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 151) false)
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 13) true)
              (Tree.witness (-192 / 151) false))
            (Tree.witness (-50000000 / 38852541) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 73) true)
                    (Tree.split
                      (Tree.witness (64 / 13) true)
                      (Tree.witness (-115 / 192) true)))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-60607241 / 100000000) true)
                          (Tree.split
                            (Tree.witness (64 / 13) true)
                            (Tree.witness (-115 / 192) true)))
                        (Tree.witness (31 / 192) false))
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-115 / 192) true))))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 73) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (64 / 13) true))
                        (Tree.witness (15679283 / 100000000) false))
                      (Tree.witness (-50000000 / 38852541) false)))
                  (Tree.witness (31 / 192) false))))
            (Tree.witness (-24 / 19) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (64 / 13) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (64 / 13) true)
                      (Tree.witness (-50000000 / 38852541) false))
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-60607241 / 100000000) true)))))
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-50000000 / 18699419) true))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-50000000 / 38852541) false))))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRLRLR : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (9 / 16), (3 / 16), (7 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (9 / 16), (3 / 16), (7 / 32)⟩ : Box) 3 cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRLRL : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (3 / 16), (7 / 32)⟩ : Box) := by
  have hl : left (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (3 / 16), (7 / 32)⟩ : Box) 2 = (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (15 / 32), (31 / 64), (17 / 32), (9 / 16), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (3 / 16), (7 / 32)⟩ : Box) 2 = (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (9 / 16), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (3 / 16), (7 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRLRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRLRLR)

private def cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 13) true)
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.witness (64 / 13) true)
          (Tree.witness (15679283 / 100000000) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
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
          (Tree.witness (-192 / 151) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRLRR : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (3 / 16), (7 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (3 / 16), (7 / 32)⟩ : Box) 2 cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRLR : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (3 / 16), (7 / 32)⟩ : Box) := by
  have hl : left (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (3 / 16), (7 / 32)⟩ : Box) 1 = (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (3 / 16), (7 / 32)⟩ : Box) 1 = (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (3 / 16), (7 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRLRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRLRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRL : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (3 / 16), (7 / 32)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (3 / 16), (7 / 32)⟩ : Box) 0 = (⟨(-7 / 32), (-13 / 64), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (3 / 16), (7 / 32)⟩ : Box) 0 = (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (3 / 16), (7 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRLR)

private def cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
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
                      (Tree.witness (-192 / 151) false)
                      (Tree.split
                        (Tree.witness (-50000000 / 18699419) true)
                        (Tree.witness (25000000 / 5300587) true)))
                    (Tree.witness (25000000 / 5300587) true))))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 151) false)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (24 / 5) true)
                (Tree.witness (-50000000 / 18699419) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (25000000 / 5300587) true))))))
    (Tree.witness (25000000 / 5300587) true))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRL : Exterior false true false (⟨(-7 / 32), (-13 / 64), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-13 / 64), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 1 cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRLLTree : Tree :=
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
                  (Tree.witness (64 / 13) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.split
                        (Tree.witness (64 / 13) true)
                        (Tree.witness (15679283 / 100000000) false)))
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (24 / 5) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (24 / 5) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-192 / 73) true))
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 73) true)
                    (Tree.witness (24 / 5) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (-49 / 192) true)
                    (Tree.witness (25000000 / 5300587) true))))))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 13) true)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.split
                (Tree.witness (31 / 192) false)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.witness (15679283 / 100000000) false)))
                    (Tree.witness (25000000 / 5300587) true))))
              (Tree.witness (31 / 192) false)))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (25000000 / 5300587) true))))))
      (Tree.witness (24 / 5) true)))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRLL : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (15 / 32), (31 / 64), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (15 / 32), (31 / 64), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 3 cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (64 / 13) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 73) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (24 / 5) true)))
          (Tree.witness (24 / 5) true)))
      (Tree.witness (-50000000 / 18699419) true))
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (25000000 / 5300587) true)))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRLRLLL : Exterior false true false (⟨(-13 / 64), (-25 / 128), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-13 / 64), (-25 / 128), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) 1 cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRLRLLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRLRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-50000000 / 18699419) true))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.witness (24 / 5) true)
              (Tree.witness (-192 / 73) true))
            (Tree.witness (64 / 13) true)))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 73) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (64 / 13) true)
                (Tree.split
                  (Tree.witness (-192 / 151) false)
                  (Tree.witness (24 / 5) true)))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (31 / 192) false)
                  (Tree.witness (24 / 5) true))
                (Tree.witness (31 / 192) false))
              (Tree.witness (-192 / 73) true))
            (Tree.split
              (Tree.witness (24 / 5) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (24 / 5) true)
                    (Tree.witness (-29 / 48) true))
                  (Tree.witness (64 / 13) true))
                (Tree.split
                  (Tree.witness (31 / 192) false)
                  (Tree.split
                    (Tree.witness (24 / 5) true)
                    (Tree.split
                      (Tree.witness (31 / 192) false)
                      (Tree.witness (25000000 / 5300587) true))))))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-50000000 / 18699419) true))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.witness (24 / 5) true)
              (Tree.witness (-192 / 73) true))
            (Tree.witness (25000000 / 5300587) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.split
                (Tree.witness (24 / 5) true)
                (Tree.witness (-192 / 73) true))
              (Tree.witness (-50000000 / 18699419) true))))
        (Tree.split
          (Tree.witness (-192 / 73) true)
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-50000000 / 18699419) true)))))
      (Tree.split
        (Tree.witness (-192 / 73) true)
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.split
                (Tree.witness (24 / 5) true)
                (Tree.split
                  (Tree.witness (-192 / 73) true)
                  (Tree.witness (24 / 5) true)))
              (Tree.witness (-50000000 / 18699419) true)))))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRLRLLRL : Exterior false true false (⟨(-25 / 128), (-3 / 16), (-13 / 32), (-51 / 128), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-25 / 128), (-3 / 16), (-13 / 32), (-51 / 128), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) 2 cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRLRLLRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRLRLLRRTree : Tree :=
  (Tree.split
    (Tree.witness (64 / 13) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (24 / 5) true)
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 151) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (24 / 5) true)))
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-192 / 151) false)
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.witness (25000000 / 5300587) true))))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRLRLLRR : Exterior false true false (⟨(-25 / 128), (-3 / 16), (-51 / 128), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-25 / 128), (-3 / 16), (-51 / 128), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) 2 cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRLRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRLRLLR : Exterior false true false (⟨(-25 / 128), (-3 / 16), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) := by
  have hl : left (⟨(-25 / 128), (-3 / 16), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) 1 = (⟨(-25 / 128), (-3 / 16), (-13 / 32), (-51 / 128), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-25 / 128), (-3 / 16), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) 1 = (⟨(-25 / 128), (-3 / 16), (-51 / 128), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-25 / 128), (-3 / 16), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRLRLLRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRLRLLRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRLRLL : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) := by
  have hl : left (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) 0 = (⟨(-13 / 64), (-25 / 128), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) 0 = (⟨(-25 / 128), (-3 / 16), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRLRLLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRLRLLR)

private def cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.witness (-50000000 / 18699419) true))
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-50000000 / 18699419) true))))
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRLRLR : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 0 cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRLRL : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (1 / 4)⟩ : Box) 4 = (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (1 / 4)⟩ : Box) 4 = (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRLRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRLRLR)

private def cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (24 / 5) true)
                (Tree.witness (-50000000 / 18699419) true))))
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (31 / 192) false)
                (Tree.witness (-50000000 / 18699419) true))))
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (24 / 5) true)
                (Tree.witness (-50000000 / 18699419) true))))))
      (Tree.witness (-50000000 / 18699419) true))
    (Tree.split
      (Tree.split
        (Tree.witness (24 / 5) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.split
                (Tree.witness (24 / 5) true)
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.witness (24 / 5) true)))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (-32 / 25) false)))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRLRRLL : Exterior false true false (⟨(-13 / 64), (-25 / 128), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (7 / 32), (15 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-13 / 64), (-25 / 128), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (7 / 32), (15 / 64)⟩ : Box) 1 cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRLRRLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 73) true)
            (Tree.split
              (Tree.split
                (Tree.witness (24 / 5) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-192 / 73) true)))
          (Tree.witness (31 / 192) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 73) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-192 / 73) true)
                  (Tree.witness (25000000 / 5300587) true)))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (31 / 192) false)
                  (Tree.witness (-25 / 96) true))
                (Tree.witness (31 / 192) false))
              (Tree.witness (-50000000 / 18699419) true))
            (Tree.split
              (Tree.witness (24 / 5) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (24 / 5) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-50000000 / 18699419) true))
                      (Tree.witness (25000000 / 5300587) true)))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (31 / 192) false)
                  (Tree.split
                    (Tree.witness (24 / 5) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-50000000 / 18699419) true))
                      (Tree.witness (25000000 / 5300587) true)))))))))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.split
                (Tree.witness (24 / 5) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-8 / 3) true)))
          (Tree.witness (31 / 192) false))))
    (Tree.witness (-192 / 73) true))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRLRRLRL : Exterior false true false (⟨(-25 / 128), (-3 / 16), (-13 / 32), (-51 / 128), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (7 / 32), (15 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-25 / 128), (-3 / 16), (-13 / 32), (-51 / 128), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (7 / 32), (15 / 64)⟩ : Box) 2 cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRLRRLRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRLRRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (24 / 5) true)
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
          (Tree.witness (64 / 13) true)))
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
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (25000000 / 5300587) true)))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRLRRLRRL : Exterior false true false (⟨(-25 / 128), (-3 / 16), (-51 / 128), (-25 / 64), (31 / 64), (63 / 128), (35 / 64), (9 / 16), (7 / 32), (15 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-25 / 128), (-3 / 16), (-51 / 128), (-25 / 64), (31 / 64), (63 / 128), (35 / 64), (9 / 16), (7 / 32), (15 / 64)⟩ : Box) 3 cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRLRRLRRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRLRRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (24 / 5) true)
          (Tree.witness (-50000000 / 18699419) true))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (24 / 5) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-50000000 / 18699419) true))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (31 / 192) false)
                  (Tree.witness (24 / 5) true)))
              (Tree.witness (24 / 5) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (-32 / 25) false)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-50000000 / 18699419) true)))))))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (25000000 / 5300587) true)))))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRLRRLRRRL : Exterior false true false (⟨(-25 / 128), (-3 / 16), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (7 / 32), (15 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-25 / 128), (-3 / 16), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (7 / 32), (15 / 64)⟩ : Box) 4 cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRLRRLRRRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRLRRLRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (-50000000 / 38852541) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (24 / 5) true))
            (Tree.witness (-32 / 25) false))
          (Tree.witness (-50000000 / 18699419) true))
        (Tree.split
          (Tree.witness (24 / 5) true)
          (Tree.witness (-50000000 / 38852541) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-50000000 / 18699419) true))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-50000000 / 18699419) true))
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-32 / 25) false))
        (Tree.split
          (Tree.split
            (Tree.witness (24 / 5) true)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (-32 / 25) false)
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.witness (-50000000 / 38852541) false))))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRLRRLRRRR : Exterior false true false (⟨(-25 / 128), (-3 / 16), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (71 / 128), (9 / 16), (7 / 32), (15 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-25 / 128), (-3 / 16), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (71 / 128), (9 / 16), (7 / 32), (15 / 64)⟩ : Box) 4 cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRLRRLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRLRRLRRR : Exterior false true false (⟨(-25 / 128), (-3 / 16), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (35 / 64), (9 / 16), (7 / 32), (15 / 64)⟩ : Box) := by
  have hl : left (⟨(-25 / 128), (-3 / 16), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (35 / 64), (9 / 16), (7 / 32), (15 / 64)⟩ : Box) 3 = (⟨(-25 / 128), (-3 / 16), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-25 / 128), (-3 / 16), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (35 / 64), (9 / 16), (7 / 32), (15 / 64)⟩ : Box) 3 = (⟨(-25 / 128), (-3 / 16), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (71 / 128), (9 / 16), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-25 / 128), (-3 / 16), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (35 / 64), (9 / 16), (7 / 32), (15 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRLRRLRRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRLRRLRRRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRLRRLRR : Exterior false true false (⟨(-25 / 128), (-3 / 16), (-51 / 128), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (7 / 32), (15 / 64)⟩ : Box) := by
  have hl : left (⟨(-25 / 128), (-3 / 16), (-51 / 128), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (7 / 32), (15 / 64)⟩ : Box) 2 = (⟨(-25 / 128), (-3 / 16), (-51 / 128), (-25 / 64), (31 / 64), (63 / 128), (35 / 64), (9 / 16), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-25 / 128), (-3 / 16), (-51 / 128), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (7 / 32), (15 / 64)⟩ : Box) 2 = (⟨(-25 / 128), (-3 / 16), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (35 / 64), (9 / 16), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-25 / 128), (-3 / 16), (-51 / 128), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (7 / 32), (15 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRLRRLRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRLRRLRRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRLRRLR : Exterior false true false (⟨(-25 / 128), (-3 / 16), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (7 / 32), (15 / 64)⟩ : Box) := by
  have hl : left (⟨(-25 / 128), (-3 / 16), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (7 / 32), (15 / 64)⟩ : Box) 1 = (⟨(-25 / 128), (-3 / 16), (-13 / 32), (-51 / 128), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-25 / 128), (-3 / 16), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (7 / 32), (15 / 64)⟩ : Box) 1 = (⟨(-25 / 128), (-3 / 16), (-51 / 128), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-25 / 128), (-3 / 16), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (7 / 32), (15 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRLRRLRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRLRRLRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRLRRL : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (7 / 32), (15 / 64)⟩ : Box) := by
  have hl : left (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (7 / 32), (15 / 64)⟩ : Box) 0 = (⟨(-13 / 64), (-25 / 128), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (7 / 32), (15 / 64)⟩ : Box) 0 = (⟨(-25 / 128), (-3 / 16), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (7 / 32), (15 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRLRRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRLRRLR)

private def cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.witness (-50000000 / 18699419) true))
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true)))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRLRRRL : Exterior false true false (⟨(-13 / 64), (-25 / 128), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-13 / 64), (-25 / 128), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) 1 cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRLRRRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRLRRRRLTree : Tree :=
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
          (Tree.witness (-25 / 96) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (25000000 / 5300587) true)))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (31 / 192) false)
                  (Tree.witness (-1638027 / 6250000) true))))))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-8 / 3) true)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (-50000000 / 18699419) true))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRLRRRRL : Exterior false true false (⟨(-25 / 128), (-3 / 16), (-13 / 32), (-51 / 128), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-25 / 128), (-3 / 16), (-13 / 32), (-51 / 128), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) 2 cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRLRRRRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRLRRRRRTree : Tree :=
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
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) true)
                      (Tree.witness (25000000 / 5300587) true)))
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-50000000 / 18699419) true))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-8 / 3) true)
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-50000000 / 18699419) true))
                      (Tree.witness (25000000 / 5300587) true)))
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) true)
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.witness (-50000000 / 18699419) true))))
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) true)
                      (Tree.witness (25000000 / 5300587) true))))
                (Tree.split
                  (Tree.witness (-8 / 3) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) true)
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.witness (-50000000 / 18699419) true)))))))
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
                        (Tree.witness (-50000000 / 38852541) false))
                      (Tree.witness (25000000 / 5300587) true)))
                  (Tree.witness (25000000 / 5300587) true))))))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (25000000 / 5300587) true))))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRLRRRRR : Exterior false true false (⟨(-25 / 128), (-3 / 16), (-51 / 128), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-25 / 128), (-3 / 16), (-51 / 128), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) 2 cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRLRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRLRRRR : Exterior false true false (⟨(-25 / 128), (-3 / 16), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-25 / 128), (-3 / 16), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) 1 = (⟨(-25 / 128), (-3 / 16), (-13 / 32), (-51 / 128), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-25 / 128), (-3 / 16), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) 1 = (⟨(-25 / 128), (-3 / 16), (-51 / 128), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-25 / 128), (-3 / 16), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRLRRRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRLRRRRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRLRRR : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) 0 = (⟨(-13 / 64), (-25 / 128), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) 0 = (⟨(-25 / 128), (-3 / 16), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRLRRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRLRRRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRLRR : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 4 = (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 4 = (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRLRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRLRRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRLR : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 3 = (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 3 = (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRLRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRLRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRL : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 2 = (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (15 / 32), (31 / 64), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 2 = (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRLR)

private def cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRRTree : Tree :=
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
                (Tree.witness (-50000000 / 38852541) false)))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (-32 / 25) false)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.split
                          (Tree.witness (25000000 / 5300587) true)
                          (Tree.witness (-32 / 25) false)))
                      (Tree.witness (25000000 / 5300587) true))))))
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRR : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 2 cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRR : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 1 = (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 1 = (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 0 = (⟨(-7 / 32), (-13 / 64), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 0 = (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) 4 = (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) 4 = (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) 3 = (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) 3 = (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) 2 = (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (7 / 16), (15 / 32), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) 2 = (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRRR)

public theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRR_checked : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) := cover5LLRRRRRLRLRLRLLLLRLRLRRLRRR
private def cover5LLRRRRRRRLRLLRRLRRLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-192 / 145) false)
      (Tree.split
        (Tree.witness (-192 / 143) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-4 / 3) false)
                (Tree.witness (-11 / 32) true))
              (Tree.witness (-48 / 35) false))
            (Tree.witness (-4 / 3) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 71) false)
                (Tree.split
                  (Tree.witness (-64 / 47) false)
                  (Tree.split
                    (Tree.witness (-21 / 64) true)
                    (Tree.split
                      (Tree.witness (-59 / 192) true)
                      (Tree.witness (-64 / 47) false)))))
              (Tree.split
                (Tree.witness (-192 / 143) false)
                (Tree.split
                  (Tree.witness (-96 / 71) false)
                  (Tree.split
                    (Tree.witness (-61 / 192) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-64 / 47) false)
                          (Tree.witness (-1 / 3) true))
                        (Tree.witness (-192 / 139) false))
                      (Tree.witness (-96 / 71) false))))))
            (Tree.witness (-192 / 143) false)))))
    (Tree.witness (-48 / 35) false))

private theorem cover5LLRRRRRRRLRLLRRLRRLRRRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (11 / 16), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (11 / 16), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 3 cover5LLRRRRRRRLRLLRRLRRLRRRRTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLRRLRRLRRRR_checked : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (11 / 16), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := cover5LLRRRRRRRLRLLRRLRRLRRRR
private def cover5LLRRRRRRRLRRLRRLLRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-192 / 143) false)
    (Tree.split
      (Tree.witness (-64 / 47) false)
      (Tree.witness (-139 / 192) true)))

private theorem cover5LLRRRRRRRLRRLRRLLRRL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 4), (3 / 8)⟩ : Box) 0 cover5LLRRRRRRRLRRLRRLLRRLTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRRLRRLLRRL_checked : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 4), (3 / 8)⟩ : Box) := cover5LLRRRRRRRLRRLRRLLRRL
private def cover5LLRRRRRRRLRRLRRLLRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 15) true)
              (Tree.witness (-67 / 96) true))
            (Tree.witness (-17 / 24) true))
          (Tree.witness (-137 / 192) true))
        (Tree.witness (96 / 23) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-17 / 24) true)
                  (Tree.witness (64 / 15) true))
                (Tree.witness (-192 / 137) false))
              (Tree.witness (-96 / 71) false))
            (Tree.witness (-45 / 64) true))
          (Tree.witness (-137 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 23) true)
              (Tree.split
                (Tree.witness (96 / 23) true)
                (Tree.witness (-24 / 17) false)))
            (Tree.witness (48 / 11) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 15) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (96 / 23) true)
                    (Tree.split
                      (Tree.witness (11 / 96) false)
                      (Tree.witness (-137 / 192) true)))
                  (Tree.witness (96 / 23) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-45 / 64) true)
                  (Tree.witness (192 / 47) true))
                (Tree.split
                  (Tree.witness (-133 / 192) true)
                  (Tree.split
                    (Tree.witness (4) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (192 / 47) true)
                        (Tree.split
                          (Tree.witness (-133 / 192) true)
                          (Tree.split
                            (Tree.witness (-23 / 32) true)
                            (Tree.witness (4) true))))
                      (Tree.witness (-67 / 96) true))))))
            (Tree.witness (64 / 15) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-23 / 32) true)
        (Tree.split
          (Tree.witness (-32 / 23) false)
          (Tree.witness (-11 / 16) true)))
      (Tree.split
        (Tree.witness (-23 / 32) true)
        (Tree.split
          (Tree.witness (-192 / 139) false)
          (Tree.split
            (Tree.witness (-192 / 137) false)
            (Tree.witness (-139 / 192) true))))))

private theorem cover5LLRRRRRRRLRRLRRLLRRRRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-3 / 16), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-3 / 16), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) 2 cover5LLRRRRRRRLRRLRRLLRRRRRTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRRLRRLLRRRRR_checked : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-3 / 16), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) := cover5LLRRRRRRRLRRLRRLLRRRRR
private def cover5RLRRRLLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 85) true)
          (Tree.witness (-37 / 96) true))
        (Tree.witness (-50000000 / 18699419) true))
      (Tree.split
        (Tree.witness (-49 / 96) true)
        (Tree.witness (-50000000 / 18699419) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-41 / 96) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 83) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-7 / 12) true)
                  (Tree.witness (-32 / 13) true))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.witness (-16 / 7) true)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-77 / 192) true)
                  (Tree.witness (-50000000 / 18699419) true))
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-31 / 64) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-50000000 / 18699419) true)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-23 / 48) true)
                            (Tree.split
                              (Tree.witness (15679283 / 100000000) false)
                              (Tree.witness (-73 / 192) true)))
                          (Tree.witness (-64 / 25) true)))
                      (Tree.split
                        (Tree.witness (-50000000 / 18699419) true)
                        (Tree.split
                          (Tree.witness (7 / 64) false)
                          (Tree.witness (-109 / 192) true))))
                    (Tree.witness (-77 / 192) true)))
                (Tree.witness (-91 / 192) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-12 / 5) true)
                    (Tree.witness (-41 / 96) true))
                  (Tree.witness (-50000000 / 18699419) true))
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-47 / 96) true)
                  (Tree.split
                    (Tree.witness (19 / 192) false)
                    (Tree.split
                      (Tree.witness (-73 / 192) true)
                      (Tree.witness (17 / 192) false))))
                (Tree.witness (-33 / 64) true))))))
      (Tree.split
        (Tree.witness (-35 / 64) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-31 / 64) true)
            (Tree.witness (-101 / 192) true))))))

private theorem cover5RLRRRLLRLLL : Exterior false true false (⟨(0), (1 / 4), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 4), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 cover5RLRRRLLRLLLTree (by decide +kernel)

private def cover5RLRRRLLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 23) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 17) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-91 / 192) true)
                  (Tree.witness (-64 / 27) true))
                (Tree.witness (-47 / 96) true)))
            (Tree.witness (-192 / 17) false)))
        (Tree.witness (-50000000 / 18699419) true))
      (Tree.witness (-64 / 27) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (5 / 48) false)
          (Tree.split
            (Tree.witness (-89 / 192) true)
            (Tree.witness (1 / 16) false)))
        (Tree.split
          (Tree.witness (5 / 48) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-12) false)
              (Tree.witness (5 / 64) false))
            (Tree.witness (7 / 96) false))))
      (Tree.split
        (Tree.witness (-35 / 64) true)
        (Tree.witness (-50000000 / 18699419) true))))

private theorem cover5RLRRRLLRLLR : Exterior false true false (⟨(1 / 4), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(1 / 4), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 cover5RLRRRLLRLLRTree (by decide +kernel)


private theorem cover5RLRRRLLRLL : Exterior false true false (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(0), (1 / 4), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover5RLRRRLLRLLL) (hr.symm ▸ cover5RLRRRLLRLLR)

private def cover5RLRRRLLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-71 / 192) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-77 / 192) true)
          (Tree.witness (-192 / 11) false))
        (Tree.split
          (Tree.witness (-89 / 192) true)
          (Tree.witness (-96 / 5) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (-29 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-17 / 48) true)
              (Tree.witness (-192 / 13) false))
            (Tree.witness (-5 / 12) true)))
        (Tree.split
          (Tree.witness (-17 / 32) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-27 / 64) true)
              (Tree.witness (-192 / 11) false))
            (Tree.witness (-23 / 48) true))))))

private theorem cover5RLRRRLLRLR : Exterior false true false (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 0 cover5RLRRRLLRLRTree (by decide +kernel)


private theorem cover5RLRRRLLRL : Exterior false true false (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover5RLRRRLLRLL) (hr.symm ▸ cover5RLRRRLLRLR)

private def cover5RLRRRLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 18699419) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 25) true)
              (Tree.witness (15679283 / 100000000) false))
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
                            (Tree.witness (15679283 / 100000000) false)
                            (Tree.witness (-50000000 / 18699419) true)))
                        (Tree.witness (15679283 / 100000000) false))
                      (Tree.witness (-1 / 3) true))
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (15679283 / 100000000) false))))
                  (Tree.witness (-50000000 / 18699419) true)))
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.split
                  (Tree.witness (23 / 192) false)
                  (Tree.witness (-50000000 / 18699419) true)))))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 71) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-96 / 35) true)))
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (-50000000 / 18699419) true)))
    (Tree.split
      (Tree.witness (-50000000 / 18699419) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-16) false))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-50000000 / 18699419) true))))

private theorem cover5RLRRRLLRRL : Exterior false true false (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 0 cover5RLRRRLLRRLTree (by decide +kernel)

private def cover5RLRRRLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-59 / 192) true)
          (Tree.witness (-29 / 96) true))
        (Tree.witness (-64 / 23) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-35 / 96) true)
              (Tree.split
                (Tree.witness (-61 / 192) true)
                (Tree.split
                  (Tree.witness (-61 / 192) true)
                  (Tree.split
                    (Tree.witness (-25 / 64) true)
                    (Tree.split
                      (Tree.witness (-96 / 35) true)
                      (Tree.witness (-77 / 192) true))))))
            (Tree.witness (-13 / 32) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-11 / 32) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-96 / 35) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-64 / 23) true)
                      (Tree.witness (-3 / 8) true))
                    (Tree.witness (-3) true)))))
            (Tree.witness (-3 / 8) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-17 / 48) true)
              (Tree.witness (-48 / 17) true))
            (Tree.witness (-85 / 192) true))
          (Tree.split
            (Tree.witness (-48 / 17) true)
            (Tree.witness (-25 / 64) true)))))
    (Tree.witness (-32) false))

private theorem cover5RLRRRLLRRR : Exterior false true false (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 0 cover5RLRRRLLRRRTree (by decide +kernel)


private theorem cover5RLRRRLLRR : Exterior false true false (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover5RLRRRLLRRL) (hr.symm ▸ cover5RLRRRLLRRR)


private theorem cover5RLRRRLLR : Exterior false true false (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover5RLRRRLLRL) (hr.symm ▸ cover5RLRRRLLRR)

public theorem cover5RLRRRLLR_checked : Exterior false true false (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) := cover5RLRRRLLR
private def cover7LLRLRRRRLRRRRLLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-45 / 64) true)
          (Tree.split
            (Tree.witness (-73 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 49) true)
                    (Tree.split
                      (Tree.witness (-143 / 192) true)
                      (Tree.witness (96 / 25) true)))
                  (Tree.witness (-47 / 64) true))
                (Tree.witness (-143 / 192) true))
              (Tree.witness (-3 / 4) true))))
        (Tree.witness (-143 / 192) true))
      (Tree.witness (-73 / 96) true))
    (Tree.witness (-49 / 64) true))

private theorem cover7LLRLRRRRLRRRRLLRRLLL : Exterior false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 0 cover7LLRLRRRRLRRRRLLRRLLLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRRLLRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 49) true)
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 17) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 25) true)
                  (Tree.split
                    (Tree.witness (64 / 17) true)
                    (Tree.split
                      (Tree.witness (-143 / 192) true)
                      (Tree.witness (48 / 13) true))))
                (Tree.witness (192 / 49) true)))
            (Tree.witness (64 / 17) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 25) true)
                  (Tree.witness (-139 / 192) true))
                (Tree.witness (-35 / 48) true))
              (Tree.witness (-47 / 64) true))
            (Tree.witness (48 / 13) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-35 / 48) true)
                      (Tree.witness (96 / 25) true))
                    (Tree.witness (-192 / 131) false))
                  (Tree.witness (-17 / 24) true))
                (Tree.witness (-35 / 48) true))
              (Tree.witness (-47 / 64) true))
            (Tree.split
              (Tree.witness (192 / 127) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 43) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-35 / 48) true)
                      (Tree.witness (48 / 13) true))
                    (Tree.split
                      (Tree.witness (-35 / 48) true)
                      (Tree.witness (3 / 2) false))))
                (Tree.witness (96 / 25) true))))))
      (Tree.witness (192 / 49) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-47 / 64) true)
            (Tree.witness (48 / 13) true))
          (Tree.split
            (Tree.witness (-35 / 48) true)
            (Tree.split
              (Tree.witness (192 / 53) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (64 / 17) true)
                    (Tree.split
                      (Tree.witness (-143 / 192) true)
                      (Tree.witness (48 / 13) true)))
                  (Tree.witness (-47 / 64) true))
                (Tree.witness (-143 / 192) true)))))
        (Tree.split
          (Tree.witness (-23 / 32) true)
          (Tree.split
            (Tree.witness (-73 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-137 / 192) true)
                    (Tree.split
                      (Tree.witness (-143 / 192) true)
                      (Tree.witness (96 / 65) false)))
                  (Tree.witness (-71 / 96) true))
                (Tree.witness (-3 / 4) true))
              (Tree.witness (-3 / 4) true)))))
      (Tree.witness (-71 / 96) true)))

private theorem cover7LLRLRRRRLRRRRLLRRLLR : Exterior false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 0 cover7LLRLRRRRLRRRRLLRRLLRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRRLLRRLL : Exterior false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-1), (-7 / 8), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-1), (-7 / 8), (1 / 2), (3 / 4)⟩ : Box) 4 = (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-1), (-7 / 8), (1 / 2), (3 / 4)⟩ : Box) 4 = (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-1), (-7 / 8), (1 / 2), (3 / 4)⟩ : Box) 4 (hl.symm ▸ cover7LLRLRRRRLRRRRLLRRLLL) (hr.symm ▸ cover7LLRLRRRRLRRRRLLRRLLR)

private def cover7LLRLRRRRLRRRRLLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-73 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-71 / 96) true)
                      (Tree.split
                        (Tree.witness (3 / 2) false)
                        (Tree.witness (-35 / 48) true)))
                    (Tree.split
                      (Tree.witness (-71 / 96) true)
                      (Tree.split
                        (Tree.witness (96 / 65) false)
                        (Tree.split
                          (Tree.split
                            (Tree.split
                              (Tree.witness (96 / 65) false)
                              (Tree.split
                                (Tree.witness (-143 / 192) true)
                                (Tree.witness (3 / 2) false)))
                            (Tree.witness (-71 / 96) true))
                          (Tree.witness (-3 / 4) true)))))
                  (Tree.witness (-139 / 192) true))
                (Tree.witness (-143 / 192) true))
              (Tree.witness (-3 / 4) true)))
          (Tree.split
            (Tree.witness (-73 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-47 / 64) true)
                      (Tree.split
                        (Tree.witness (-96 / 65) false)
                        (Tree.split
                          (Tree.split
                            (Tree.split
                              (Tree.split
                                (Tree.witness (-143 / 192) true)
                                (Tree.witness (96 / 65) false))
                              (Tree.witness (3 / 32) false))
                            (Tree.witness (-47 / 64) true))
                          (Tree.witness (-143 / 192) true))))
                    (Tree.split
                      (Tree.witness (19 / 192) false)
                      (Tree.split
                        (Tree.witness (-192 / 131) false)
                        (Tree.witness (3 / 32) false))))
                  (Tree.witness (-192 / 133) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-71 / 96) true)
                    (Tree.split
                      (Tree.witness (-49 / 64) true)
                      (Tree.split
                        (Tree.witness (192 / 131) false)
                        (Tree.witness (-73 / 96) true))))
                  (Tree.witness (-73 / 96) true)))
              (Tree.witness (-143 / 192) true))))
        (Tree.witness (-143 / 192) true))
      (Tree.witness (-49 / 64) true))
    (Tree.witness (-37 / 48) true))

private theorem cover7LLRLRRRRLRRRRLLRRLRL : Exterior false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) 0 cover7LLRLRRRRLRRRRLLRRLRLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRRLLRRLRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (3 / 2) false)
          (Tree.split
            (Tree.witness (96 / 65) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-16 / 11) false)
                (Tree.split
                  (Tree.witness (-192 / 131) false)
                  (Tree.witness (-71 / 96) true)))
              (Tree.witness (3 / 2) false))))
        (Tree.witness (96 / 25) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 13) true)
                (Tree.witness (-71 / 96) true))
              (Tree.witness (64 / 17) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (64 / 43) false)
                    (Tree.split
                      (Tree.witness (-139 / 192) true)
                      (Tree.split
                        (Tree.witness (-143 / 192) true)
                        (Tree.witness (64 / 43) false))))
                  (Tree.witness (-47 / 64) true))
                (Tree.witness (-71 / 96) true))
              (Tree.witness (64 / 43) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-143 / 192) true)
              (Tree.split
                (Tree.witness (3 / 2) false)
                (Tree.witness (-35 / 48) true)))
            (Tree.split
              (Tree.witness (-71 / 96) true)
              (Tree.split
                (Tree.witness (192 / 131) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-139 / 192) true)
                      (Tree.split
                        (Tree.witness (-3 / 4) true)
                        (Tree.witness (-5 / 16) true)))
                    (Tree.witness (-143 / 192) true))
                  (Tree.witness (-3 / 4) true))))))
        (Tree.split
          (Tree.witness (96 / 25) true)
          (Tree.witness (-3 / 4) true))))
    (Tree.witness (64 / 43) false))

private theorem cover7LLRLRRRRLRRRRLLRRLRRLLLL : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-1 / 8), (-1 / 16), (3 / 4), (13 / 16), (-7 / 8), (-13 / 16), (5 / 8), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (-1 / 16), (-1 / 8), (-1 / 16), (3 / 4), (13 / 16), (-7 / 8), (-13 / 16), (5 / 8), (3 / 4)⟩ : Box) 4 cover7LLRLRRRRLRRRRLLRRLRRLLLLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRRLLRRLRRLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 131) false)
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 65) false)
            (Tree.split
              (Tree.witness (-29 / 96) true)
              (Tree.witness (192 / 131) false)))
          (Tree.witness (-59 / 192) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 65) false)
          (Tree.witness (96 / 65) false))
        (Tree.split
          (Tree.witness (-192 / 131) false)
          (Tree.split
            (Tree.witness (-96 / 65) false)
            (Tree.split
              (Tree.witness (-61 / 192) true)
              (Tree.witness (96 / 65) false))))))
    (Tree.split
      (Tree.witness (64 / 43) false)
      (Tree.split
        (Tree.witness (192 / 131) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 131) false)
            (Tree.witness (-145 / 192) true))
          (Tree.witness (64 / 43) false)))))

private theorem cover7LLRLRRRRLRRRRLLRRLRRLLLRLL : Exterior false false false (⟨(-1 / 8), (-3 / 32), (-1 / 8), (-1 / 16), (3 / 4), (13 / 16), (-13 / 16), (-3 / 4), (5 / 8), (11 / 16)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (-3 / 32), (-1 / 8), (-1 / 16), (3 / 4), (13 / 16), (-13 / 16), (-3 / 4), (5 / 8), (11 / 16)⟩ : Box) 1 cover7LLRLRRRRLRRRRLLRRLRRLLLRLLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRRLLRRLRRLLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 133) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-143 / 192) true)
                    (Tree.witness (96 / 65) false))
                  (Tree.witness (19 / 192) false)))
              (Tree.witness (16 / 11) false))
            (Tree.witness (19 / 192) false))
          (Tree.witness (192 / 133) false))
        (Tree.split
          (Tree.witness (3 / 32) false)
          (Tree.split
            (Tree.witness (-29 / 96) true)
            (Tree.witness (3 / 32) false))))
      (Tree.split
        (Tree.split
          (Tree.witness (-47 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-59 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-47 / 64) true)
                    (Tree.witness (-61 / 192) true))
                  (Tree.witness (-29 / 96) true)))
              (Tree.witness (192 / 131) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-143 / 192) true)
                    (Tree.witness (-61 / 192) true))
                  (Tree.witness (-59 / 192) true))
                (Tree.witness (-71 / 96) true))
              (Tree.witness (-3 / 4) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (3 / 32) false)
                (Tree.witness (-3 / 4) true))
              (Tree.witness (-145 / 192) true))
            (Tree.witness (-73 / 96) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-5 / 16) true)
              (Tree.split
                (Tree.witness (192 / 131) false)
                (Tree.split
                  (Tree.witness (192 / 133) false)
                  (Tree.split
                    (Tree.witness (-3 / 4) true)
                    (Tree.witness (-59 / 192) true)))))
            (Tree.split
              (Tree.witness (-29 / 96) true)
              (Tree.witness (-143 / 192) true))))))
    (Tree.split
      (Tree.split
        (Tree.witness (48 / 13) true)
        (Tree.split
          (Tree.witness (-145 / 192) true)
          (Tree.witness (96 / 65) false)))
      (Tree.split
        (Tree.witness (-143 / 192) true)
        (Tree.split
          (Tree.witness (-37 / 48) true)
          (Tree.split
            (Tree.witness (192 / 131) false)
            (Tree.witness (-49 / 64) true))))))

private theorem cover7LLRLRRRRLRRRRLLRRLRRLLLRLR : Exterior false false false (⟨(-3 / 32), (-1 / 16), (-1 / 8), (-1 / 16), (3 / 4), (13 / 16), (-13 / 16), (-3 / 4), (5 / 8), (11 / 16)⟩ : Box) :=
  check_sound false false false (⟨(-3 / 32), (-1 / 16), (-1 / 8), (-1 / 16), (3 / 4), (13 / 16), (-13 / 16), (-3 / 4), (5 / 8), (11 / 16)⟩ : Box) 1 cover7LLRLRRRRLRRRRLLRRLRRLLLRLRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRRLLRRLRRLLLRL : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-1 / 8), (-1 / 16), (3 / 4), (13 / 16), (-13 / 16), (-3 / 4), (5 / 8), (11 / 16)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-1 / 8), (-1 / 16), (3 / 4), (13 / 16), (-13 / 16), (-3 / 4), (5 / 8), (11 / 16)⟩ : Box) 0 = (⟨(-1 / 8), (-3 / 32), (-1 / 8), (-1 / 16), (3 / 4), (13 / 16), (-13 / 16), (-3 / 4), (5 / 8), (11 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-1 / 8), (-1 / 16), (3 / 4), (13 / 16), (-13 / 16), (-3 / 4), (5 / 8), (11 / 16)⟩ : Box) 0 = (⟨(-3 / 32), (-1 / 16), (-1 / 8), (-1 / 16), (3 / 4), (13 / 16), (-13 / 16), (-3 / 4), (5 / 8), (11 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (-1 / 16), (-1 / 8), (-1 / 16), (3 / 4), (13 / 16), (-13 / 16), (-3 / 4), (5 / 8), (11 / 16)⟩ : Box) 0 (hl.symm ▸ cover7LLRLRRRRLRRRRLLRRLRRLLLRLL) (hr.symm ▸ cover7LLRLRRRRLRRRRLLRRLRRLLLRLR)

private def cover7LLRLRRRRLRRRRLLRRLRRLLLRRTree : Tree :=
  (Tree.split
    (Tree.witness (3 / 2) false)
    (Tree.split
      (Tree.split
        (Tree.witness (-61 / 192) true)
        (Tree.split
          (Tree.witness (192 / 131) false)
          (Tree.witness (-5 / 16) true)))
      (Tree.witness (96 / 65) false)))

private theorem cover7LLRLRRRRLRRRRLLRRLRRLLLRR : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-1 / 8), (-1 / 16), (3 / 4), (13 / 16), (-13 / 16), (-3 / 4), (11 / 16), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (-1 / 16), (-1 / 8), (-1 / 16), (3 / 4), (13 / 16), (-13 / 16), (-3 / 4), (11 / 16), (3 / 4)⟩ : Box) 0 cover7LLRLRRRRLRRRRLLRRLRRLLLRRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRRLLRRLRRLLLR : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-1 / 8), (-1 / 16), (3 / 4), (13 / 16), (-13 / 16), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-1 / 8), (-1 / 16), (3 / 4), (13 / 16), (-13 / 16), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 4 = (⟨(-1 / 8), (-1 / 16), (-1 / 8), (-1 / 16), (3 / 4), (13 / 16), (-13 / 16), (-3 / 4), (5 / 8), (11 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-1 / 8), (-1 / 16), (3 / 4), (13 / 16), (-13 / 16), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 4 = (⟨(-1 / 8), (-1 / 16), (-1 / 8), (-1 / 16), (3 / 4), (13 / 16), (-13 / 16), (-3 / 4), (11 / 16), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (-1 / 16), (-1 / 8), (-1 / 16), (3 / 4), (13 / 16), (-13 / 16), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 4 (hl.symm ▸ cover7LLRLRRRRLRRRRLLRRLRRLLLRL) (hr.symm ▸ cover7LLRLRRRRLRRRRLLRRLRRLLLRR)


private theorem cover7LLRLRRRRLRRRRLLRRLRRLLL : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-1 / 8), (-1 / 16), (3 / 4), (13 / 16), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-1 / 8), (-1 / 16), (3 / 4), (13 / 16), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 3 = (⟨(-1 / 8), (-1 / 16), (-1 / 8), (-1 / 16), (3 / 4), (13 / 16), (-7 / 8), (-13 / 16), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-1 / 8), (-1 / 16), (3 / 4), (13 / 16), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 3 = (⟨(-1 / 8), (-1 / 16), (-1 / 8), (-1 / 16), (3 / 4), (13 / 16), (-13 / 16), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (-1 / 16), (-1 / 8), (-1 / 16), (3 / 4), (13 / 16), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 3 (hl.symm ▸ cover7LLRLRRRRLRRRRLLRRLRRLLLL) (hr.symm ▸ cover7LLRLRRRRLRRRRLLRRLRRLLLR)

private def cover7LLRLRRRRLRRRRLLRRLRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-16 / 11) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-23 / 32) true)
            (Tree.witness (-64 / 43) false))
          (Tree.witness (-3 / 4) true)))
      (Tree.witness (-35 / 48) true))
    (Tree.split
      (Tree.witness (16 / 11) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 131) false)
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 65) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 131) false)
                    (Tree.witness (-47 / 64) true))
                  (Tree.witness (-71 / 96) true)))
              (Tree.witness (64 / 43) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-139 / 192) true)
              (Tree.witness (96 / 65) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 131) false)
                (Tree.witness (-143 / 192) true))
              (Tree.split
                (Tree.witness (96 / 65) false)
                (Tree.split
                  (Tree.witness (-21 / 64) true)
                  (Tree.witness (-35 / 48) true))))))
        (Tree.split
          (Tree.witness (48 / 13) true)
          (Tree.split
            (Tree.witness (-35 / 48) true)
            (Tree.split
              (Tree.witness (-73 / 96) true)
              (Tree.witness (192 / 53) true)))))))

private theorem cover7LLRLRRRRLRRRRLLRRLRRLLRL : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-1 / 8), (-1 / 16), (13 / 16), (7 / 8), (-7 / 8), (-13 / 16), (5 / 8), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (-1 / 16), (-1 / 8), (-1 / 16), (13 / 16), (7 / 8), (-7 / 8), (-13 / 16), (5 / 8), (3 / 4)⟩ : Box) 4 cover7LLRLRRRRLRRRRLLRRLRRLLRLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRRLLRRLRRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-96 / 65) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-73 / 96) true)
              (Tree.split
                (Tree.witness (-96 / 65) false)
                (Tree.witness (-3 / 4) true)))
            (Tree.split
              (Tree.witness (-73 / 96) true)
              (Tree.split
                (Tree.witness (-192 / 131) false)
                (Tree.witness (-3 / 4) true))))
          (Tree.witness (-3 / 4) true))
        (Tree.witness (-49 / 64) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (16 / 11) false)
          (Tree.witness (-192 / 131) false))
        (Tree.witness (16 / 11) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-61 / 192) true)
                  (Tree.witness (96 / 65) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-31 / 96) true)
                    (Tree.split
                      (Tree.witness (-139 / 192) true)
                      (Tree.witness (-61 / 192) true)))
                  (Tree.witness (-47 / 64) true)))
              (Tree.witness (-61 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-31 / 96) true)
                  (Tree.witness (96 / 67) false))
                (Tree.split
                  (Tree.witness (-31 / 96) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 133) false)
                      (Tree.witness (-59 / 192) true))
                    (Tree.witness (-3 / 4) true))))
              (Tree.witness (-21 / 64) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 65) false)
              (Tree.split
                (Tree.witness (-64 / 43) false)
                (Tree.split
                  (Tree.witness (-1 / 3) true)
                  (Tree.split
                    (Tree.witness (192 / 131) false)
                    (Tree.witness (-143 / 192) true)))))
            (Tree.split
              (Tree.witness (-96 / 65) false)
              (Tree.split
                (Tree.witness (-5 / 16) true)
                (Tree.split
                  (Tree.witness (-65 / 192) true)
                  (Tree.split
                    (Tree.witness (-61 / 192) true)
                    (Tree.witness (-47 / 64) true)))))))
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 131) false)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 131) false)
                (Tree.witness (-73 / 96) true))
              (Tree.witness (64 / 43) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-73 / 96) true)
              (Tree.witness (192 / 131) false))
            (Tree.split
              (Tree.witness (-73 / 96) true)
              (Tree.witness (96 / 67) false)))))))

private theorem cover7LLRLRRRRLRRRRLLRRLRRLLRR : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-1 / 8), (-1 / 16), (13 / 16), (7 / 8), (-13 / 16), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (-1 / 16), (-1 / 8), (-1 / 16), (13 / 16), (7 / 8), (-13 / 16), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 4 cover7LLRLRRRRLRRRRLLRRLRRLLRRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRRLLRRLRRLLR : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-1 / 8), (-1 / 16), (13 / 16), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-1 / 8), (-1 / 16), (13 / 16), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 3 = (⟨(-1 / 8), (-1 / 16), (-1 / 8), (-1 / 16), (13 / 16), (7 / 8), (-7 / 8), (-13 / 16), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-1 / 8), (-1 / 16), (13 / 16), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 3 = (⟨(-1 / 8), (-1 / 16), (-1 / 8), (-1 / 16), (13 / 16), (7 / 8), (-13 / 16), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (-1 / 16), (-1 / 8), (-1 / 16), (13 / 16), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 3 (hl.symm ▸ cover7LLRLRRRRLRRRRLLRRLRRLLRL) (hr.symm ▸ cover7LLRLRRRRLRRRRLLRRLRRLLRR)


private theorem cover7LLRLRRRRLRRRRLLRRLRRLL : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-1 / 8), (-1 / 16), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-1 / 8), (-1 / 16), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 2 = (⟨(-1 / 8), (-1 / 16), (-1 / 8), (-1 / 16), (3 / 4), (13 / 16), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-1 / 8), (-1 / 16), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 2 = (⟨(-1 / 8), (-1 / 16), (-1 / 8), (-1 / 16), (13 / 16), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (-1 / 16), (-1 / 8), (-1 / 16), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 2 (hl.symm ▸ cover7LLRLRRRRLRRRRLLRRLRRLLL) (hr.symm ▸ cover7LLRLRRRRLRRRRLLRRLRRLLR)

private def cover7LLRLRRRRLRRRRLLRRLRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (64 / 17) true)
    (Tree.split
      (Tree.witness (48 / 13) true)
      (Tree.split
        (Tree.witness (-73 / 96) true)
        (Tree.witness (32 / 9) true))))

private theorem cover7LLRLRRRRLRRRRLLRRLRRLR : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-1 / 16), (0), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (-1 / 16), (-1 / 16), (0), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 2 cover7LLRLRRRRLRRRRLLRRLRRLRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRRLLRRLRRL : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-1 / 8), (0), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-1 / 8), (0), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 1 = (⟨(-1 / 8), (-1 / 16), (-1 / 8), (-1 / 16), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-1 / 8), (0), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 1 = (⟨(-1 / 8), (-1 / 16), (-1 / 16), (0), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (-1 / 16), (-1 / 8), (0), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 1 (hl.symm ▸ cover7LLRLRRRRLRRRRLLRRLRRLL) (hr.symm ▸ cover7LLRLRRRRLRRRRLLRRLRRLR)

private def cover7LLRLRRRRLRRRRLLRRLRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-73 / 96) true)
              (Tree.split
                (Tree.witness (96 / 65) false)
                (Tree.witness (-3 / 4) true)))
            (Tree.split
              (Tree.witness (-73 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (96 / 65) false)
                    (Tree.witness (-71 / 96) true))
                  (Tree.witness (-3 / 4) true))
                (Tree.witness (-3 / 4) true))))
          (Tree.witness (-3 / 4) true))
        (Tree.witness (-73 / 96) true))
      (Tree.witness (-49 / 64) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (96 / 65) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 43) false)
                (Tree.witness (-143 / 192) true))
              (Tree.witness (3 / 2) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-31 / 96) true)
                    (Tree.split
                      (Tree.witness (-35 / 48) true)
                      (Tree.witness (-61 / 192) true)))
                  (Tree.witness (-71 / 96) true))
                (Tree.witness (-143 / 192) true))
              (Tree.witness (96 / 65) false))))
        (Tree.witness (64 / 17) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-71 / 96) true)
              (Tree.witness (64 / 43) false))
            (Tree.split
              (Tree.witness (-71 / 96) true)
              (Tree.witness (16 / 11) false)))
          (Tree.split
            (Tree.witness (-35 / 48) true)
            (Tree.split
              (Tree.witness (-73 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-65 / 192) true)
                  (Tree.witness (-145 / 192) true))
                (Tree.witness (-145 / 192) true)))))
        (Tree.witness (-3 / 4) true))))

private theorem cover7LLRLRRRRLRRRRLLRRLRRRLLL : Exterior false false false (⟨(-1 / 16), (0), (-1 / 8), (-1 / 16), (3 / 4), (13 / 16), (-7 / 8), (-13 / 16), (5 / 8), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 16), (0), (-1 / 8), (-1 / 16), (3 / 4), (13 / 16), (-7 / 8), (-13 / 16), (5 / 8), (3 / 4)⟩ : Box) 4 cover7LLRLRRRRLRRRRLLRRLRRRLLLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRRLLRRLRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (3 / 32) false)
          (Tree.witness (-3 / 4) true))
        (Tree.witness (-49 / 64) true))
      (Tree.witness (-49 / 64) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 65) false)
                (Tree.witness (3 / 32) false))
              (Tree.witness (-1 / 3) true))
            (Tree.witness (-5 / 16) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-31 / 96) true)
                  (Tree.witness (192 / 133) false))
                (Tree.witness (-47 / 64) true))
              (Tree.witness (-31 / 96) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-21 / 64) true)
                  (Tree.split
                    (Tree.witness (-5 / 16) true)
                    (Tree.witness (-143 / 192) true)))
                (Tree.witness (1 / 12) false))
              (Tree.witness (-21 / 64) true))))
        (Tree.split
          (Tree.witness (192 / 131) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-73 / 96) true)
              (Tree.witness (48 / 13) true))
            (Tree.split
              (Tree.witness (-73 / 96) true)
              (Tree.witness (192 / 131) false)))))
      (Tree.split
        (Tree.split
          (Tree.witness (17 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-73 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-65 / 192) true)
                  (Tree.witness (-3 / 4) true))
                (Tree.witness (-145 / 192) true)))
            (Tree.witness (5 / 64) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (-143 / 192) true)
            (Tree.witness (1 / 12) false))
          (Tree.witness (-37 / 48) true)))))

private theorem cover7LLRLRRRRLRRRRLLRRLRRRLLR : Exterior false false false (⟨(-1 / 16), (0), (-1 / 8), (-1 / 16), (3 / 4), (13 / 16), (-13 / 16), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 16), (0), (-1 / 8), (-1 / 16), (3 / 4), (13 / 16), (-13 / 16), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 4 cover7LLRLRRRRLRRRRLLRRLRRRLLRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRRLLRRLRRRLL : Exterior false false false (⟨(-1 / 16), (0), (-1 / 8), (-1 / 16), (3 / 4), (13 / 16), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 16), (0), (-1 / 8), (-1 / 16), (3 / 4), (13 / 16), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 3 = (⟨(-1 / 16), (0), (-1 / 8), (-1 / 16), (3 / 4), (13 / 16), (-7 / 8), (-13 / 16), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 16), (0), (-1 / 8), (-1 / 16), (3 / 4), (13 / 16), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 3 = (⟨(-1 / 16), (0), (-1 / 8), (-1 / 16), (3 / 4), (13 / 16), (-13 / 16), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 16), (0), (-1 / 8), (-1 / 16), (3 / 4), (13 / 16), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 3 (hl.symm ▸ cover7LLRLRRRRLRRRRLLRRLRRRLLL) (hr.symm ▸ cover7LLRLRRRRLRRRRLLRRLRRRLLR)

private def cover7LLRLRRRRLRRRRLLRRLRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-49 / 64) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-143 / 192) true)
                (Tree.split
                  (Tree.witness (64 / 43) false)
                  (Tree.witness (-47 / 64) true)))
              (Tree.split
                (Tree.witness (-143 / 192) true)
                (Tree.split
                  (Tree.witness (16 / 11) false)
                  (Tree.witness (-35 / 48) true))))
            (Tree.witness (-47 / 64) true))
          (Tree.witness (-3 / 4) true))
        (Tree.witness (-145 / 192) true)))
    (Tree.split
      (Tree.witness (-49 / 64) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-71 / 96) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-65 / 192) true)
                    (Tree.witness (16 / 11) false))
                  (Tree.split
                    (Tree.witness (-1 / 3) true)
                    (Tree.witness (-145 / 192) true))))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-5 / 16) true)
                    (Tree.witness (-73 / 96) true))
                  (Tree.witness (-73 / 96) true))
                (Tree.split
                  (Tree.witness (-31 / 96) true)
                  (Tree.split
                    (Tree.witness (-65 / 192) true)
                    (Tree.witness (-3 / 4) true)))))
            (Tree.split
              (Tree.split
                (Tree.witness (-73 / 96) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-21 / 64) true)
                    (Tree.witness (-145 / 192) true))
                  (Tree.witness (-145 / 192) true)))
              (Tree.split
                (Tree.witness (-73 / 96) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1 / 3) true)
                    (Tree.witness (-145 / 192) true))
                  (Tree.witness (-145 / 192) true)))))
          (Tree.witness (-143 / 192) true))
        (Tree.witness (-145 / 192) true))))

private theorem cover7LLRLRRRRLRRRRLLRRLRRRLR : Exterior false false false (⟨(-1 / 16), (0), (-1 / 8), (-1 / 16), (13 / 16), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 16), (0), (-1 / 8), (-1 / 16), (13 / 16), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 3 cover7LLRLRRRRLRRRRLLRRLRRRLRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRRLLRRLRRRL : Exterior false false false (⟨(-1 / 16), (0), (-1 / 8), (-1 / 16), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 16), (0), (-1 / 8), (-1 / 16), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 2 = (⟨(-1 / 16), (0), (-1 / 8), (-1 / 16), (3 / 4), (13 / 16), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 16), (0), (-1 / 8), (-1 / 16), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 2 = (⟨(-1 / 16), (0), (-1 / 8), (-1 / 16), (13 / 16), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 16), (0), (-1 / 8), (-1 / 16), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 2 (hl.symm ▸ cover7LLRLRRRRLRRRRLLRRLRRRLL) (hr.symm ▸ cover7LLRLRRRRLRRRRLLRRLRRRLR)

private def cover7LLRLRRRRLRRRRLLRRLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-47 / 64) true)
      (Tree.split
        (Tree.witness (-151 / 192) true)
        (Tree.witness (192 / 53) true)))
    (Tree.witness (-149 / 192) true))

private theorem cover7LLRLRRRRLRRRRLLRRLRRRR : Exterior false false false (⟨(-1 / 16), (0), (-1 / 16), (0), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 16), (0), (-1 / 16), (0), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 2 cover7LLRLRRRRLRRRRLLRRLRRRRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRRLLRRLRRR : Exterior false false false (⟨(-1 / 16), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 16), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 1 = (⟨(-1 / 16), (0), (-1 / 8), (-1 / 16), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 16), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 1 = (⟨(-1 / 16), (0), (-1 / 16), (0), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 16), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 1 (hl.symm ▸ cover7LLRLRRRRLRRRRLLRRLRRRL) (hr.symm ▸ cover7LLRLRRRRLRRRRLLRRLRRRR)


private theorem cover7LLRLRRRRLRRRRLLRRLRR : Exterior false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 0 = (⟨(-1 / 8), (-1 / 16), (-1 / 8), (0), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 0 = (⟨(-1 / 16), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 0 (hl.symm ▸ cover7LLRLRRRRLRRRRLLRRLRRL) (hr.symm ▸ cover7LLRLRRRRLRRRRLLRRLRRR)


private theorem cover7LLRLRRRRLRRRRLLRRLR : Exterior false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 4 = (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 4 = (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 4 (hl.symm ▸ cover7LLRLRRRRLRRRRLLRRLRL) (hr.symm ▸ cover7LLRLRRRRLRRRRLLRRLRR)


private theorem cover7LLRLRRRRLRRRRLLRRL : Exterior false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 3 = (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-1), (-7 / 8), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 3 = (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 3 (hl.symm ▸ cover7LLRLRRRRLRRRRLLRRLL) (hr.symm ▸ cover7LLRLRRRRLRRRRLLRRLR)

private def cover7LLRLRRRRLRRRRLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-73 / 96) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-71 / 96) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-16 / 11) false)
                    (Tree.witness (-23 / 32) true))
                  (Tree.witness (-139 / 192) true)))
              (Tree.split
                (Tree.witness (-71 / 96) true)
                (Tree.split
                  (Tree.witness (-192 / 131) false)
                  (Tree.witness (-23 / 32) true))))
            (Tree.witness (-139 / 192) true))
          (Tree.witness (-143 / 192) true))
        (Tree.witness (-3 / 4) true)))
    (Tree.split
      (Tree.witness (-37 / 48) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-47 / 64) true)
                (Tree.split
                  (Tree.witness (-16 / 11) false)
                  (Tree.split
                    (Tree.witness (-96 / 65) false)
                    (Tree.witness (-145 / 192) true))))
              (Tree.witness (-64 / 43) false))
            (Tree.witness (-96 / 67) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-143 / 192) true)
              (Tree.split
                (Tree.witness (-25 / 32) true)
                (Tree.split
                  (Tree.witness (-3 / 2) false)
                  (Tree.witness (-149 / 192) true))))
            (Tree.witness (-37 / 48) true)))
        (Tree.witness (-145 / 192) true))))

private theorem cover7LLRLRRRRLRRRRLLRRR : Exterior false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (7 / 8), (1), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (7 / 8), (1), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 3 cover7LLRLRRRRLRRRRLLRRRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRRLLRR : Exterior false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (1), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (1), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 2 = (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (1), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 2 = (⟨(-1 / 8), (0), (-1 / 8), (0), (7 / 8), (1), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (1), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 2 (hl.symm ▸ cover7LLRLRRRRLRRRRLLRRL) (hr.symm ▸ cover7LLRLRRRRLRRRRLLRRR)

public theorem cover7LLRLRRRRLRRRRLLRR_checked : Exterior false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (1), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := cover7LLRLRRRRLRRRRLLRR

end CFM.Six.PhaseCover
