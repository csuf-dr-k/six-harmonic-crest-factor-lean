module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover3LLRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-37 / 192) true)
                (Tree.witness (21 / 32) false))
              (Tree.witness (-19 / 96) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 41) true)
                (Tree.witness (131 / 192) false))
              (Tree.witness (-96 / 11) true)))
          (Tree.split
            (Tree.witness (-13 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (139 / 192) false)
                  (Tree.witness (-41 / 192) true))
                (Tree.witness (127 / 192) false))
              (Tree.split
                (Tree.witness (-37 / 192) true)
                (Tree.witness (67 / 96) false)))))
        (Tree.split
          (Tree.witness (-48 / 11) true)
          (Tree.split
            (Tree.witness (-1 / 4) true)
            (Tree.witness (-16 / 3) true))))
      (Tree.witness (2 / 3) false))
    (Tree.split
      (Tree.witness (-19 / 96) true)
      (Tree.split
        (Tree.split
          (Tree.witness (48 / 17) false)
          (Tree.split
            (Tree.split
              (Tree.witness (125 / 192) false)
              (Tree.witness (-47 / 192) true))
            (Tree.witness (96 / 37) false)))
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover3LLRRRLL : Exterior true false false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 cover3LLRRRLLTree (by decide +kernel)

private def cover3LLRRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 25) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (149 / 192) false)
                (Tree.witness (-192 / 125) false))
              (Tree.witness (133 / 192) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-8) true)
                (Tree.witness (-192 / 29) true))
              (Tree.witness (-48 / 5) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (47 / 64) false)
                (Tree.witness (-3 / 2) false))
              (Tree.witness (65 / 96) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 9) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-64 / 9) true)
                      (Tree.witness (-37 / 192) true))
                    (Tree.split
                      (Tree.witness (-192 / 25) true)
                      (Tree.split
                        (Tree.witness (-31 / 192) true)
                        (Tree.witness (-192 / 23) true)))))
                (Tree.witness (-48 / 7) true))
              (Tree.split
                (Tree.witness (137 / 192) false)
                (Tree.witness (-64 / 7) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (35 / 48) false)
                (Tree.witness (-64 / 43) false))
              (Tree.witness (65 / 96) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 25) true)
                    (Tree.split
                      (Tree.witness (-77 / 96) true)
                      (Tree.witness (-157 / 192) true)))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-161 / 192) true)
                        (Tree.witness (137 / 192) false))
                      (Tree.split
                        (Tree.witness (-163 / 192) true)
                        (Tree.witness (-192 / 19) true)))
                    (Tree.witness (-161 / 192) true)))
                (Tree.witness (-64 / 41) false))
              (Tree.split
                (Tree.witness (137 / 192) false)
                (Tree.split
                  (Tree.witness (-48 / 5) true)
                  (Tree.witness (65 / 96) false)))))))
      (Tree.split
        (Tree.witness (-192 / 31) true)
        (Tree.split
          (Tree.witness (-192 / 31) true)
          (Tree.witness (-192 / 113) false))))
    (Tree.split
      (Tree.witness (67 / 96) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (59 / 96) false)
            (Tree.witness (-192 / 23) true))
          (Tree.split
            (Tree.witness (119 / 192) false)
            (Tree.witness (-192 / 13) true)))
        (Tree.witness (61 / 96) false))))

private theorem cover3LLRRRLRL : Exterior true false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) 3 cover3LLRRRLRLTree (by decide +kernel)

private def cover3LLRRRLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-64 / 7) true)
      (Tree.witness (-17 / 96) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 5) true)
            (Tree.split
              (Tree.witness (-96 / 11) true)
              (Tree.split
                (Tree.witness (-192 / 19) true)
                (Tree.split
                  (Tree.witness (-55 / 64) true)
                  (Tree.witness (-48 / 5) true)))))
          (Tree.split
            (Tree.witness (-192 / 25) true)
            (Tree.split
              (Tree.witness (-64 / 9) true)
              (Tree.witness (-85 / 96) true))))
        (Tree.witness (-32 / 3) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-11 / 64) true)
              (Tree.split
                (Tree.witness (-96 / 7) true)
                (Tree.witness (16 / 7) false)))
            (Tree.split
              (Tree.witness (-35 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-5 / 32) true)
                  (Tree.witness (-32 / 3) true))
                (Tree.witness (-11 / 64) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-19 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-15 / 16) true)
                  (Tree.witness (-96 / 11) true))
                (Tree.witness (32 / 15) false)))
            (Tree.split
              (Tree.witness (-13 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-181 / 192) true)
                  (Tree.witness (-32 / 3) true))
                (Tree.witness (-19 / 96) true)))))
        (Tree.witness (-96 / 7) true))))

private theorem cover3LLRRRLRRLLL : Exterior true false false (⟨(-1), (-3 / 4), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(-1), (-3 / 4), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 cover3LLRRRLRRLLLTree (by decide +kernel)

private def cover3LLRRRLRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-35 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 5) true)
            (Tree.split
              (Tree.witness (-5 / 24) true)
              (Tree.witness (-192 / 17) true)))
          (Tree.witness (-7 / 32) true)))
      (Tree.witness (-5 / 24) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 19) true)
                (Tree.witness (-1 / 6) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-85 / 96) true)
                  (Tree.witness (-192 / 19) true))
                (Tree.split
                  (Tree.witness (-169 / 192) true)
                  (Tree.witness (-12) true))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-41 / 48) true)
                  (Tree.witness (-192 / 17) true))
                (Tree.witness (-35 / 192) true))
              (Tree.witness (-161 / 192) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 39) false)
                (Tree.witness (-19 / 96) true))
              (Tree.witness (-29 / 32) true))
            (Tree.witness (-192 / 115) false)))
        (Tree.split
          (Tree.witness (-96 / 7) true)
          (Tree.split
            (Tree.witness (-32 / 3) true)
            (Tree.split
              (Tree.witness (-192 / 17) true)
              (Tree.split
                (Tree.witness (-96 / 7) true)
                (Tree.witness (-96 / 5) true))))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-3 / 16) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-167 / 192) true)
                  (Tree.witness (-192 / 13) true))
                (Tree.witness (-35 / 192) true)))
            (Tree.witness (-1 / 6) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-41 / 192) true)
              (Tree.split
                (Tree.witness (-29 / 32) true)
                (Tree.witness (-13 / 64) true)))
            (Tree.witness (-19 / 96) true)))
        (Tree.split
          (Tree.witness (-96 / 5) true)
          (Tree.split
            (Tree.witness (-192 / 13) true)
            (Tree.split
              (Tree.witness (-15 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-13 / 64) true)
                  (Tree.witness (-16) true))
                (Tree.witness (-43 / 192) true))))))))

private theorem cover3LLRRRLRRLLR : Exterior true false false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 cover3LLRRRLRRLLRTree (by decide +kernel)


private theorem cover3LLRRRLRRLL : Exterior true false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(-1), (-3 / 4), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(-3 / 4), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover3LLRRRLRRLLL) (hr.symm ▸ cover3LLRRRLRRLLR)

private def cover3LLRRRLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-96 / 13) true)
      (Tree.split
        (Tree.witness (-192 / 25) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 7) true)
              (Tree.split
                (Tree.witness (-13 / 64) true)
                (Tree.witness (-31 / 32) true)))
            (Tree.witness (-16 / 9) false))
          (Tree.witness (-48 / 5) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (-8) true)
        (Tree.witness (-47 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 119) false)
          (Tree.witness (-192 / 17) true))
        (Tree.split
          (Tree.witness (-64 / 37) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-12) true)
              (Tree.witness (-15 / 64) true))
            (Tree.witness (-192 / 19) true))))))

private theorem cover3LLRRRLRRLR : Exterior true false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 0 cover3LLRRRLRRLRTree (by decide +kernel)


private theorem cover3LLRRRLRRL : Exterior true false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover3LLRRRLRRLL) (hr.symm ▸ cover3LLRRRLRRLR)

private def cover3LLRRRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-96 / 5) true)
      (Tree.split
        (Tree.witness (48 / 19) false)
        (Tree.witness (-64 / 3) true)))
    (Tree.split
      (Tree.witness (-192 / 11) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (113 / 192) false))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (-24) true))))

private theorem cover3LLRRRLRRR : Exterior true false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (0), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (0), (1)⟩ : Box) 4 cover3LLRRRLRRRTree (by decide +kernel)


private theorem cover3LLRRRLRR : Exterior true false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover3LLRRRLRRL) (hr.symm ▸ cover3LLRRRLRRR)


private theorem cover3LLRRRLR : Exterior true false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover3LLRRRLRL) (hr.symm ▸ cover3LLRRRLRR)


private theorem cover3LLRRRL : Exterior true false false (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover3LLRRRLL) (hr.symm ▸ cover3LLRRRLR)

public theorem cover3LLRRRL_checked : Exterior true false false (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := cover3LLRRRL
private def cover5LLRRRRRLLLRLRRLLLRRRRRRRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-113 / 192) true)
                (Tree.witness (96 / 19) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (96 / 19) true)
                  (Tree.witness (15679283 / 100000000) false))))
            (Tree.split
              (Tree.witness (-7 / 12) true)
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
                      (Tree.witness (-19 / 32) true))
                    (Tree.witness (-19 / 32) true))
                  (Tree.witness (-19 / 32) true)))))
          (Tree.split
            (Tree.witness (192 / 37) true)
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.witness (-55 / 192) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (96 / 19) true)
              (Tree.split
                (Tree.witness (-115 / 192) true)
                (Tree.witness (25000000 / 5300587) true)))))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (-115 / 192) true)
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-17 / 64) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (64 / 13) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (25000000 / 5300587) true)))))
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
                (Tree.witness (-7 / 24) true))
              (Tree.witness (15679283 / 100000000) false)))))))

private theorem cover5LLRRRRRLLLRLRRLLLRRRRRRRRRLL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 3 cover5LLRRRRRLLLRLRRLLLRRRRRRRRRLLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRLLLRRRRRRRRRLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-60607241 / 100000000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-55 / 192) true)
          (Tree.split
            (Tree.witness (-55 / 96) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 19) true)
            (Tree.split
              (Tree.witness (-115 / 192) true)
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (-19 / 32) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-29 / 96) true)
            (Tree.split
              (Tree.witness (-29 / 48) true)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-115 / 192) true))
        (Tree.witness (-19 / 32) true))))

private theorem cover5LLRRRRRLLLRLRRLLLRRRRRRRRRLRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (7 / 16), (15 / 32), (3 / 16), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (7 / 16), (15 / 32), (3 / 16), (1 / 4)⟩ : Box) 4 cover5LLRRRRRLLLRLRRLLLRRRRRRRRRLRLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRLLLRRRRRRRRRLRRLTree : Tree :=
  (Tree.witness (-115 / 192) true)

private theorem cover5LLRRRRRLLLRLRRLLLRRRRRRRRRLRRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) 0 cover5LLRRRRRLLLRLRRLLLRRRRRRRRRLRRLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRLLLRRRRRRRRRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-115 / 192) true)))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-19 / 32) true)))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.split
                  (Tree.witness (-113 / 192) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true)))))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-115 / 192) true)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-19 / 32) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-19 / 32) true)
          (Tree.witness (-7 / 24) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-29 / 48) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-53 / 192) true)))
      (Tree.split
        (Tree.witness (-7 / 12) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-55 / 192) true)
              (Tree.witness (-19 / 32) true))
            (Tree.witness (-115 / 192) true))))))

private theorem cover5LLRRRRRLLLRLRRLLLRRRRRRRRRLRRRL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (7 / 32), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (7 / 32), (1 / 4)⟩ : Box) 1 cover5LLRRRRRLLLRLRRLLLRRRRRRRRRLRRRLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRLLLRRRRRRRRRLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-115 / 192) true)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.witness (-19 / 32) true)
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-55 / 192) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-55 / 192) true)
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-113 / 192) true))
            (Tree.witness (15679283 / 100000000) false))))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRLLLRLRRLLLRRRRRRRRRLRRRR : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (7 / 32), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-9 / 64), (-1 / 8), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (7 / 32), (1 / 4)⟩ : Box) 1 cover5LLRRRRRLLLRLRRLLLRRRRRRRRRLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLRLRRLLLRRRRRRRRRLRRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (7 / 32), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (7 / 32), (1 / 4)⟩ : Box) 0 = (⟨(-5 / 32), (-9 / 64), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (7 / 32), (1 / 4)⟩ : Box) 0 = (⟨(-9 / 64), (-1 / 8), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (7 / 32), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRRRRRRLRRRL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRRRRRRLRRRR)


private theorem cover5LLRRRRRLLLRLRRLLLRRRRRRRRRLRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRRRRRRLRRL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRRRRRRLRRR)


private theorem cover5LLRRRRRLLLRLRRLLLRRRRRRRRRLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 3 = (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (7 / 16), (15 / 32), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 3 = (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRRRRRRLRL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRRRRRRLRR)


private theorem cover5LLRRRRRLLLRLRRLLLRRRRRRRRRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-13 / 32), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-13 / 32), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 2 = (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-13 / 32), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 2 = (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-13 / 32), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRRRRRRLL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRRRRRRLR)

private def cover5LLRRRRRLLLRLRRLLLRRRRRRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-29 / 48) true)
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
            (Tree.witness (25000000 / 5300587) true)))))
    (Tree.split
      (Tree.witness (-113 / 192) true)
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRLLLRLRRLLLRRRRRRRRRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 2 cover5LLRRRRRLLLRLRRLLLRRRRRRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLRLRRLLLRRRRRRRRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 1 = (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-13 / 32), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 1 = (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRRRRRRL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRRRRRRR)

public theorem cover5LLRRRRRLLLRLRRLLLRRRRRRRRR_checked : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) := cover5LLRRRRRLLLRLRRLLLRRRRRRRRR
private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLLLTree : Tree :=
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
                    (Tree.witness (-29 / 48) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.split
                              (Tree.witness (-115 / 192) true)
                              (Tree.split
                                (Tree.witness (-60607241 / 100000000) true)
                                (Tree.witness (25000000 / 5300587) true)))
                            (Tree.witness (-50000000 / 18699419) true))
                          (Tree.witness (-60607241 / 100000000) true))
                        (Tree.witness (-60607241 / 100000000) true))))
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
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-8 / 3) true)
                          (Tree.split
                            (Tree.split
                              (Tree.witness (25000000 / 5300587) true)
                              (Tree.split
                                (Tree.witness (15679283 / 100000000) false)
                                (Tree.witness (25000000 / 5300587) true)))
                            (Tree.witness (-60607241 / 100000000) true)))
                        (Tree.witness (-29 / 48) true)))
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.split
                            (Tree.witness (15679283 / 100000000) false)
                            (Tree.witness (-60607241 / 100000000) true)))
                        (Tree.witness (15679283 / 100000000) false))))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLLL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLLRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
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
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-1638027 / 6250000) true))))
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-8 / 3) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) true)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-115 / 192) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-29 / 48) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.witness (-115 / 192) true)))))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLLRLLLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (35 / 64), (141 / 256), (31 / 128), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (35 / 64), (141 / 256), (31 / 128), (1 / 4)⟩ : Box) 4 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLLRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLLRLLLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (25000000 / 5300587) true)))))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-8 / 3) true))
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true))))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-8 / 3) true)
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) true)
                      (Tree.witness (-60607241 / 100000000) true)))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-8 / 3) true)
                  (Tree.witness (-1638027 / 6250000) true)))))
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
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (15679283 / 100000000) false)))))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.witness (-8 / 3) true)
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLLRLLLRLLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-51 / 128), (-203 / 512), (1 / 2), (129 / 256), (141 / 256), (71 / 128), (31 / 128), (63 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-51 / 128), (-203 / 512), (1 / 2), (129 / 256), (141 / 256), (71 / 128), (31 / 128), (63 / 256)⟩ : Box) 2 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLLRLLLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLLRLLLRLLRTree : Tree :=
  (Tree.split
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
                  (Tree.witness (-29 / 48) true)
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (-29 / 48) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.witness (25000000 / 5300587) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-29 / 48) true))
            (Tree.witness (25000000 / 5300587) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-29 / 48) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) true)
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.witness (-60607241 / 100000000) true))))
              (Tree.witness (-50000000 / 18699419) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-8 / 3) true))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.witness (25000000 / 5300587) true))))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLLRLLLRLLR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-203 / 512), (-101 / 256), (1 / 2), (129 / 256), (141 / 256), (71 / 128), (31 / 128), (63 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-203 / 512), (-101 / 256), (1 / 2), (129 / 256), (141 / 256), (71 / 128), (31 / 128), (63 / 256)⟩ : Box) 2 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLLRLLLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLLRLLLRLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (141 / 256), (71 / 128), (31 / 128), (63 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (141 / 256), (71 / 128), (31 / 128), (63 / 256)⟩ : Box) 1 = (⟨(-23 / 128), (-91 / 512), (-51 / 128), (-203 / 512), (1 / 2), (129 / 256), (141 / 256), (71 / 128), (31 / 128), (63 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (141 / 256), (71 / 128), (31 / 128), (63 / 256)⟩ : Box) 1 = (⟨(-23 / 128), (-91 / 512), (-203 / 512), (-101 / 256), (1 / 2), (129 / 256), (141 / 256), (71 / 128), (31 / 128), (63 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (141 / 256), (71 / 128), (31 / 128), (63 / 256)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLLRLLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLLRLLLRLLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLLRLLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-29 / 48) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.split
          (Tree.witness (-29 / 48) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-60607241 / 100000000) true)))))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (25000000 / 5300587) true))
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
              (Tree.witness (25000000 / 5300587) true)))))
      (Tree.split
        (Tree.witness (-29 / 48) true)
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
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLLRLLLRLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (141 / 256), (71 / 128), (31 / 128), (63 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (141 / 256), (71 / 128), (31 / 128), (63 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLLRLLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLLRLLLRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (141 / 256), (71 / 128), (31 / 128), (63 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (141 / 256), (71 / 128), (31 / 128), (63 / 256)⟩ : Box) 0 = (⟨(-23 / 128), (-91 / 512), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (141 / 256), (71 / 128), (31 / 128), (63 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (141 / 256), (71 / 128), (31 / 128), (63 / 256)⟩ : Box) 0 = (⟨(-91 / 512), (-45 / 256), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (141 / 256), (71 / 128), (31 / 128), (63 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (141 / 256), (71 / 128), (31 / 128), (63 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLLRLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLLRLLLRLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLLRLLLRRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLLRLLLRR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (141 / 256), (71 / 128), (63 / 256), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (141 / 256), (71 / 128), (63 / 256), (1 / 4)⟩ : Box) 0 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLLRLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLLRLLLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (141 / 256), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (141 / 256), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (141 / 256), (71 / 128), (31 / 128), (63 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (141 / 256), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (141 / 256), (71 / 128), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (141 / 256), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLLRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLLRLLLRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLLRLLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) 3 = (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (35 / 64), (141 / 256), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) 3 = (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (141 / 256), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLLRLLLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (-8 / 3) true))))
        (Tree.split
          (Tree.witness (-17 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (-115 / 192) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-29 / 48) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-50000000 / 18699419) true)))
        (Tree.split
          (Tree.witness (-8 / 3) true)
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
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
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.witness (-8 / 3) true)))))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-50000000 / 18699419) true)))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-17 / 64) true)
                      (Tree.witness (-60607241 / 100000000) true)))
                  (Tree.witness (-29 / 48) true))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))))))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLLRLLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (129 / 256), (65 / 128), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (129 / 256), (65 / 128), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) 3 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLLRLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) 2 = (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) 2 = (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (129 / 256), (65 / 128), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLLRLLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLLRLRTree : Tree :=
  (Tree.split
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
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.witness (25000000 / 5300587) true))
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
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (25000000 / 5300587) true))))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLLRLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) 2 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLLRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) 1 = (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) 1 = (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLLRLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLLRRLLTree : Tree :=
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
            (Tree.witness (-115 / 192) true)))))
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
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-29 / 48) true)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.witness (15679283 / 100000000) false))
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
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-29 / 48) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-1638027 / 6250000) true)))))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))))))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLLRRLL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) 3 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-29 / 48) true))
          (Tree.witness (-115 / 192) true))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-8 / 3) true))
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
            (Tree.witness (-17 / 64) true)
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLLRRLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-51 / 128), (-101 / 256), (129 / 256), (65 / 128), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-51 / 128), (-101 / 256), (129 / 256), (65 / 128), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) 3 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLLRRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-51 / 128), (-101 / 256), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-51 / 128), (-101 / 256), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) 2 = (⟨(-45 / 256), (-11 / 64), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-51 / 128), (-101 / 256), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) 2 = (⟨(-45 / 256), (-11 / 64), (-51 / 128), (-101 / 256), (129 / 256), (65 / 128), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-51 / 128), (-101 / 256), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLLRRLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLLRRRTree : Tree :=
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

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLLRRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-101 / 256), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-101 / 256), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) 2 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLLRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) 1 = (⟨(-45 / 256), (-11 / 64), (-51 / 128), (-101 / 256), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) 1 = (⟨(-45 / 256), (-11 / 64), (-101 / 256), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLLRRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) 0 = (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) 0 = (⟨(-45 / 256), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLLRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (15 / 64), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (15 / 64), (1 / 4)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (15 / 64), (1 / 4)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (15 / 64), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLLR)

public theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLL_checked : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (15 / 64), (1 / 4)⟩ : Box) := cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLL
private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (192 / 41) true))
                (Tree.witness (-48 / 37) false))
              (Tree.witness (-50000000 / 38852541) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-192 / 149) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.witness (-48 / 37) false))
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-48 / 37) false))))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (192 / 41) true))
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.witness (-48 / 37) false))))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (-48 / 37) false))))
                  (Tree.witness (-1638027 / 6250000) true)))))))
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-48 / 37) false))
              (Tree.witness (-50000000 / 38852541) false)))))
      (Tree.witness (-48 / 37) false)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRLL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-3 / 8), (-47 / 128), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-3 / 8), (-47 / 128), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (17 / 64), (9 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRLRTree : Tree :=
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
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-48 / 37) false))
            (Tree.witness (192 / 41) true)))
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
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.witness (-48 / 37) false))
                      (Tree.witness (25000000 / 5300587) true)))
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.witness (25000000 / 5300587) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.witness (29 / 192) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (-48 / 37) false)))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-48 / 37) false)
                    (Tree.witness (29 / 192) false))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.witness (192 / 41) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (-192 / 149) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.witness (192 / 41) true))
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.split
                    (Tree.witness (-48 / 37) false)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (192 / 41) true)))))
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-50000000 / 38852541) false)))))
      (Tree.witness (-48 / 37) false)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRLR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-47 / 128), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-47 / 128), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (17 / 64), (9 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (17 / 64), (9 / 32)⟩ : Box) 1 = (⟨(-3 / 16), (-23 / 128), (-3 / 8), (-47 / 128), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (17 / 64), (9 / 32)⟩ : Box) 1 = (⟨(-3 / 16), (-23 / 128), (-47 / 128), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (17 / 64), (9 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRLR)

public theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRL_checked : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (17 / 64), (9 / 32)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRL
private def cover5LLRRRRRRRLRLLLRLRLRLRLLRLTree : Tree :=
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
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-48 / 37) false))
                (Tree.split
                  (Tree.witness (7 / 48) false)
                  (Tree.witness (-48 / 37) false)))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false)))
      (Tree.split
        (Tree.witness (7 / 48) false)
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
                            (Tree.witness (15679283 / 100000000) false)
                            (Tree.witness (-64 / 49) false))
                          (Tree.split
                            (Tree.witness (7 / 48) false)
                            (Tree.witness (-64 / 49) false)))
                        (Tree.witness (15679283 / 100000000) false)))
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-64 / 49) false))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (192 / 43) true)
                            (Tree.witness (-64 / 49) false))
                          (Tree.witness (32 / 7) true))
                        (Tree.witness (7 / 48) false)))
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-64 / 49) false)))
              (Tree.witness (9 / 64) false)))
          (Tree.witness (15679283 / 100000000) false))))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLRL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (1 / 4), (5 / 16)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLRRLLTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLRRLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (32 / 7) true))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (7 / 48) false)
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.witness (15679283 / 100000000) false)))))
      (Tree.witness (-1638027 / 6250000) true))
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

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLRRLRL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (1 / 2), (17 / 32), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (1 / 2), (17 / 32), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLRRLRRLLLLTree : Tree :=
  (Tree.split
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
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (192 / 43) true))
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-25 / 96) true)))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 73) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-64 / 49) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 73) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (7 / 48) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-64 / 49) false))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 49) false)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (7 / 48) false)
              (Tree.witness (-64 / 49) false))))
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLRRLRRLLLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-21 / 64), (17 / 32), (9 / 16), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-21 / 64), (17 / 32), (9 / 16), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLLRRLRRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLRRLRRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192 / 43) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 43) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 73) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.witness (32 / 7) true))
          (Tree.witness (7 / 48) false))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 145) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 73) false)
                  (Tree.witness (192 / 43) true))
                (Tree.split
                  (Tree.witness (-96 / 73) false)
                  (Tree.split
                    (Tree.witness (-192 / 145) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (-96 / 73) false))
                      (Tree.witness (32 / 7) true)))))
              (Tree.witness (-96 / 73) false))
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.witness (-96 / 73) false))))
        (Tree.split
          (Tree.witness (192 / 43) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (192 / 43) true)
                (Tree.split
                  (Tree.witness (-192 / 145) false)
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.witness (32 / 7) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 73) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (-96 / 73) false)
                    (Tree.witness (9 / 64) false)))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-64 / 49) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (9 / 64) false)
                  (Tree.witness (32 / 7) true))
                (Tree.witness (9 / 64) false))
              (Tree.witness (-96 / 73) false))))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (192 / 43) true))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (192 / 43) true)
              (Tree.split
                (Tree.witness (192 / 43) true)
                (Tree.split
                  (Tree.witness (-192 / 145) false)
                  (Tree.witness (-1638027 / 6250000) true)))))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLRRLRRLLLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-21 / 64), (-5 / 16), (17 / 32), (9 / 16), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-21 / 64), (-5 / 16), (17 / 32), (9 / 16), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLLRRLRRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLRRLRRLLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) 1 = (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-21 / 64), (17 / 32), (9 / 16), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) 1 = (⟨(-3 / 16), (-11 / 64), (-21 / 64), (-5 / 16), (17 / 32), (9 / 16), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLRRLRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLRRLRRLLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLRRLRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (9 / 64) false)
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.witness (7 / 48) false))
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
              (Tree.split
                (Tree.split
                  (Tree.witness (9 / 64) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (7 / 48) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (9 / 64) false)))
                (Tree.witness (9 / 64) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 73) false)
                  (Tree.split
                    (Tree.witness (-96 / 73) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (-96 / 73) false))
                      (Tree.split
                        (Tree.witness (7 / 48) false)
                        (Tree.witness (-96 / 73) false)))))
                (Tree.witness (-192 / 145) false))))
          (Tree.witness (9 / 64) false))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLRRLRRLLRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (17 / 32), (9 / 16), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (17 / 32), (9 / 16), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLLRRLRRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLRRLRRLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (192 / 43) true)
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (32 / 7) true))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (192 / 43) true))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (32 / 7) true))
        (Tree.witness (13 / 96) false))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLRRLRRLLRRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (17 / 32), (35 / 64), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (17 / 32), (35 / 64), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLRRLRRLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLRRLRRLLRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (9 / 64) false)
            (Tree.split
              (Tree.witness (192 / 43) true)
              (Tree.witness (7 / 48) false)))
          (Tree.witness (9 / 64) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 73) false)
            (Tree.split
              (Tree.witness (-192 / 145) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (9 / 64) false)
                      (Tree.split
                        (Tree.witness (-192 / 145) false)
                        (Tree.witness (9 / 64) false)))
                    (Tree.witness (9 / 64) false))
                  (Tree.witness (-96 / 73) false))
                (Tree.split
                  (Tree.witness (192 / 43) true)
                  (Tree.witness (-96 / 73) false)))))
          (Tree.split
            (Tree.witness (9 / 64) false)
            (Tree.split
              (Tree.witness (-96 / 73) false)
              (Tree.witness (9 / 64) false)))))
      (Tree.split
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (32 / 7) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 73) false)
            (Tree.witness (192 / 43) true))
          (Tree.split
            (Tree.witness (9 / 64) false)
            (Tree.split
              (Tree.witness (-192 / 145) false)
              (Tree.split
                (Tree.witness (7 / 48) false)
                (Tree.witness (192 / 43) true)))))))
    (Tree.split
      (Tree.witness (7 / 48) false)
      (Tree.split
        (Tree.witness (9 / 64) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-125 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (9 / 64) false)
                  (Tree.witness (-41 / 64) true))
                (Tree.witness (-41 / 64) true))
              (Tree.witness (-31 / 48) true)))
          (Tree.witness (13 / 96) false)))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLRRLRRLLRRRLL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (35 / 64), (9 / 16), (11 / 16), (45 / 64), (5 / 16), (21 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (35 / 64), (9 / 16), (11 / 16), (45 / 64), (5 / 16), (21 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLLRRLRRLLRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLRRLRRLLRRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 43) true)
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (192 / 43) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-17 / 64) true)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (192 / 43) true)))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-17 / 64) true)))
              (Tree.witness (192 / 43) true)))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.witness (-192 / 145) false)))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (192 / 43) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 145) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (9 / 64) false)
                    (Tree.witness (-1638027 / 6250000) true))))))
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.witness (192 / 43) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLRRLRRLLRRRLRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-21 / 64), (-5 / 16), (35 / 64), (9 / 16), (11 / 16), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-21 / 64), (-5 / 16), (35 / 64), (9 / 16), (11 / 16), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLLRRLRRLLRRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLRRLRRLLRRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 43) true)
            (Tree.witness (9 / 64) false))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (13 / 96) false)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (192 / 43) true))
                      (Tree.witness (9 / 64) false))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (9 / 64) false)
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.split
                (Tree.witness (192 / 43) true)
                (Tree.split
                  (Tree.witness (192 / 43) true)
                  (Tree.split
                    (Tree.witness (7 / 48) false)
                    (Tree.witness (192 / 43) true)))))
            (Tree.split
              (Tree.witness (7 / 48) false)
              (Tree.split
                (Tree.witness (9 / 64) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (9 / 64) false)
                    (Tree.witness (192 / 43) true))
                  (Tree.witness (9 / 64) false)))))
          (Tree.witness (-53 / 192) true))
        (Tree.split
          (Tree.witness (7 / 48) false)
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.split
      (Tree.witness (32 / 7) true)
      (Tree.split
        (Tree.witness (192 / 43) true)
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 43) true)
            (Tree.witness (9 / 64) false))
          (Tree.witness (192 / 43) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLRRLRRLLRRRLRR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-5 / 16), (35 / 64), (9 / 16), (11 / 16), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-5 / 16), (35 / 64), (9 / 16), (11 / 16), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLLRRLRRLLRRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLRRLRRLLRRRLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (35 / 64), (9 / 16), (11 / 16), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (35 / 64), (9 / 16), (11 / 16), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) 0 = (⟨(-11 / 64), (-21 / 128), (-21 / 64), (-5 / 16), (35 / 64), (9 / 16), (11 / 16), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (35 / 64), (9 / 16), (11 / 16), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) 0 = (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-5 / 16), (35 / 64), (9 / 16), (11 / 16), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (35 / 64), (9 / 16), (11 / 16), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLRRLRRLLRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLRRLRRLLRRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLRRLRRLLRRRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (35 / 64), (9 / 16), (11 / 16), (45 / 64), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (35 / 64), (9 / 16), (11 / 16), (45 / 64), (5 / 16), (11 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (35 / 64), (9 / 16), (11 / 16), (45 / 64), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (35 / 64), (9 / 16), (11 / 16), (45 / 64), (5 / 16), (11 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (35 / 64), (9 / 16), (11 / 16), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (35 / 64), (9 / 16), (11 / 16), (45 / 64), (5 / 16), (11 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLRRLRRLLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLRRLRRLLRRRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLRRLRRLLRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (7 / 48) false)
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
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-96 / 73) false)))
                (Tree.witness (9 / 64) false))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (9 / 64) false)
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.witness (13 / 96) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 43) true)
                    (Tree.witness (-192 / 145) false))
                  (Tree.witness (32 / 7) true))
                (Tree.split
                  (Tree.witness (7 / 48) false)
                  (Tree.witness (192 / 43) true)))
              (Tree.witness (192 / 43) true))
            (Tree.split
              (Tree.witness (7 / 48) false)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (192 / 43) true)))))))
      (Tree.split
        (Tree.split
          (Tree.witness (-17 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (13 / 96) false)))
        (Tree.split
          (Tree.witness (9 / 64) false)
          (Tree.split
            (Tree.split
              (Tree.witness (13 / 96) false)
              (Tree.split
                (Tree.witness (192 / 43) true)
                (Tree.witness (9 / 64) false)))
            (Tree.witness (13 / 96) false))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLRRLRRLLRRRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (35 / 64), (9 / 16), (45 / 64), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (35 / 64), (9 / 16), (45 / 64), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRLLRRLRRLLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLRRLRRLLRRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (35 / 64), (9 / 16), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (35 / 64), (9 / 16), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (35 / 64), (9 / 16), (11 / 16), (45 / 64), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (35 / 64), (9 / 16), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (35 / 64), (9 / 16), (45 / 64), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (35 / 64), (9 / 16), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLRRLRRLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLRRLRRLLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLRRLRRLLRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (17 / 32), (9 / 16), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (17 / 32), (9 / 16), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) 2 = (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (17 / 32), (35 / 64), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (17 / 32), (9 / 16), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) 2 = (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (35 / 64), (9 / 16), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (17 / 32), (9 / 16), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLRRLRRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLRRLRRLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLRRLRRLLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) 1 = (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (17 / 32), (9 / 16), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) 1 = (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (17 / 32), (9 / 16), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLRRLRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLRRLRRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLRRLRRLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) 0 = (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) 0 = (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLRRLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLRRLRRLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLRRLRRLRTree : Tree :=
  (Tree.witness (-53 / 192) true)

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLRRLRRLR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLLRRLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLRRLRRL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (11 / 16), (23 / 32), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (11 / 16), (23 / 32), (5 / 16), (3 / 8)⟩ : Box) 4 = (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (11 / 16), (23 / 32), (5 / 16), (3 / 8)⟩ : Box) 4 = (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (11 / 16), (23 / 32), (5 / 16), (3 / 8)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLRRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLRRLRRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLRRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 145) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (9 / 64) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (7 / 48) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-4 / 3) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-96 / 73) false)))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (9 / 64) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-192 / 145) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (-4 / 3) false))))))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (9 / 64) false))))))
      (Tree.split
        (Tree.witness (9 / 64) false)
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (9 / 64) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (13 / 96) false))))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false)))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLRRLRRR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (23 / 32), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (23 / 32), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRLLRRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLRRLRR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 3 = (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (11 / 16), (23 / 32), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 3 = (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (23 / 32), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLRRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLRRLR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 2 = (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (1 / 2), (17 / 32), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 2 = (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLRRL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 1 = (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 1 = (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLRRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLRRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.split
        (Tree.witness (9 / 64) false)
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.witness (9 / 64) false)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLRRRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLRRRRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (1 / 2), (17 / 32), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (1 / 2), (17 / 32), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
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
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (13 / 96) false)
                          (Tree.witness (-1638027 / 6250000) true))
                        (Tree.witness (-13 / 48) true))))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.split
            (Tree.witness (13 / 96) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (9 / 64) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (13 / 96) false)
                          (Tree.split
                            (Tree.witness (-13 / 48) true)
                            (Tree.witness (9 / 64) false)))
                        (Tree.witness (13 / 96) false)))
                    (Tree.split
                      (Tree.witness (192 / 43) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (9 / 64) false)
                          (Tree.witness (192 / 43) true))
                        (Tree.witness (9 / 64) false))))
                  (Tree.witness (13 / 96) false)))
              (Tree.witness (13 / 96) false))))
        (Tree.witness (15679283 / 100000000) false))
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
                    (Tree.witness (192 / 43) true))
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-53 / 192) true)
                      (Tree.split
                        (Tree.witness (192 / 43) true)
                        (Tree.split
                          (Tree.witness (13 / 96) false)
                          (Tree.witness (-1638027 / 6250000) true))))))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.witness (13 / 96) false))
                (Tree.witness (-1638027 / 6250000) true)))))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-53 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.witness (9 / 64) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (9 / 64) false))))))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLRRRRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLRRRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 2 = (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (1 / 2), (17 / 32), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 2 = (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLRRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 1 = (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 1 = (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 0 = (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 0 = (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 4 = (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 4 = (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLRR)

public theorem cover5LLRRRRRRRLRLLLRLRLRLRLLR_checked : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLRLRLLR

end CFM.Six.PhaseCover
