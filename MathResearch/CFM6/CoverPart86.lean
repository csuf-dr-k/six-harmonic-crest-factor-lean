module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover3LLRRRRLLLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-41 / 192) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (47 / 64) false)
          (Tree.witness (-15 / 64) true))
        (Tree.witness (125 / 192) false))
      (Tree.split
        (Tree.witness (-13 / 64) true)
        (Tree.witness (67 / 96) false))))

private theorem cover3LLRRRRLLLLL : Exterior true false false (⟨(-1 / 2), (-1 / 4), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (-1 / 4), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 cover3LLRRRRLLLLLTree (by decide +kernel)

private def cover3LLRRRRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-5 / 24) true)
            (Tree.split
              (Tree.witness (-13 / 64) true)
              (Tree.split
                (Tree.witness (35 / 48) false)
                (Tree.witness (-37 / 192) true))))
          (Tree.witness (-23 / 96) true))
        (Tree.witness (125 / 192) false))
      (Tree.witness (-13 / 64) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-37 / 192) true)
              (Tree.split
                (Tree.witness (139 / 192) false)
                (Tree.split
                  (Tree.witness (-155 / 192) true)
                  (Tree.witness (45 / 64) false))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-51 / 64) true)
                    (Tree.split
                      (Tree.witness (-41 / 192) true)
                      (Tree.witness (-161 / 192) true)))
                  (Tree.witness (133 / 192) false))
                (Tree.split
                  (Tree.witness (-53 / 64) true)
                  (Tree.witness (35 / 48) false)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-79 / 96) true)
                  (Tree.witness (17 / 24) false))
                (Tree.witness (-155 / 192) true))))
          (Tree.split
            (Tree.witness (-43 / 192) true)
            (Tree.split
              (Tree.witness (-43 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 43) false)
                  (Tree.witness (-15 / 64) true))
                (Tree.split
                  (Tree.witness (-85 / 96) true)
                  (Tree.witness (-15 / 64) true))))))
        (Tree.witness (11 / 16) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-3 / 16) true)
            (Tree.split
              (Tree.witness (-3 / 16) true)
              (Tree.witness (-5 / 6) true)))
          (Tree.witness (-41 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-11 / 48) true)
              (Tree.split
                (Tree.witness (131 / 192) false)
                (Tree.witness (-41 / 192) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (67 / 96) false)
                (Tree.witness (-41 / 192) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (67 / 96) false)
                      (Tree.witness (-51 / 64) true))
                    (Tree.witness (-7 / 32) true))
                  (Tree.witness (43 / 64) false))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-41 / 192) true)
                      (Tree.split
                        (Tree.witness (-41 / 192) true)
                        (Tree.witness (-161 / 192) true)))
                    (Tree.witness (-15 / 64) true))
                  (Tree.split
                    (Tree.witness (64 / 21) false)
                    (Tree.witness (-23 / 96) true))))))
          (Tree.witness (-49 / 192) true)))))

private theorem cover3LLRRRRLLLLR : Exterior true false false (⟨(-1 / 4), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 4), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 cover3LLRRRRLLLLRTree (by decide +kernel)


private theorem cover3LLRRRRLLLL : Exterior true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 2), (-1 / 4), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 4), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover3LLRRRRLLLLL) (hr.symm ▸ cover3LLRRRRLLLLR)

private def cover3LLRRRRLLLRTree : Tree :=
  (Tree.split
    (Tree.witness (-1 / 4) true)
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.witness (-1 / 4) true)
        (Tree.witness (-49 / 192) true))))

private theorem cover3LLRRRRLLLR : Exterior true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 0 cover3LLRRRRLLLRTree (by decide +kernel)


private theorem cover3LLRRRRLLL : Exterior true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover3LLRRRRLLLL) (hr.symm ▸ cover3LLRRRRLLLR)

private def cover3LLRRRRLLRTree : Tree :=
  (Tree.witness (127 / 192) false)

private theorem cover3LLRRRRLLR : Exterior true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) 4 cover3LLRRRRLLRTree (by decide +kernel)


private theorem cover3LLRRRRLL : Exterior true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover3LLRRRRLLL) (hr.symm ▸ cover3LLRRRRLLR)

private def cover3LLRRRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-13 / 64) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-11 / 48) true)
          (Tree.split
            (Tree.witness (65 / 96) false)
            (Tree.witness (-23 / 96) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-15 / 64) true)
              (Tree.witness (115 / 192) false))
            (Tree.witness (-1 / 4) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 11) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (64 / 21) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.witness (-47 / 192) true)
              (Tree.witness (192 / 73) false)))))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover3LLRRRRLR : Exterior true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) 3 cover3LLRRRRLRTree (by decide +kernel)


private theorem cover3LLRRRRL : Exterior true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover3LLRRRRLL) (hr.symm ▸ cover3LLRRRRLR)

private def cover3LLRRRRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (35 / 48) false)
            (Tree.split
              (Tree.split
                (Tree.witness (137 / 192) false)
                (Tree.split
                  (Tree.witness (-16 / 11) false)
                  (Tree.witness (133 / 192) false)))
              (Tree.split
                (Tree.witness (137 / 192) false)
                (Tree.split
                  (Tree.witness (-5 / 6) true)
                  (Tree.witness (67 / 96) false)))))
          (Tree.witness (-96 / 65) false))
        (Tree.witness (2 / 3) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-35 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-157 / 192) true)
                  (Tree.witness (137 / 192) false))
                (Tree.split
                  (Tree.witness (-5 / 6) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-32 / 3) true)
                      (Tree.split
                        (Tree.witness (-37 / 192) true)
                        (Tree.witness (-79 / 96) true)))
                    (Tree.witness (-19 / 96) true)))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-157 / 192) true)
                  (Tree.witness (139 / 192) false))
                (Tree.witness (-37 / 192) true))
              (Tree.witness (-155 / 192) true)))
          (Tree.witness (-96 / 61) false))
        (Tree.split
          (Tree.witness (23 / 32) false)
          (Tree.witness (43 / 64) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (-48 / 31) false)
        (Tree.witness (43 / 64) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-157 / 192) true)
          (Tree.witness (-32 / 21) false))
        (Tree.split
          (Tree.witness (137 / 192) false)
          (Tree.witness (65 / 96) false)))))

private theorem cover3LLRRRRRLLLL : Exterior true false false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 cover3LLRRRRRLLLLTree (by decide +kernel)

private def cover3LLRRRRRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (47 / 64) false)
                (Tree.split
                  (Tree.witness (-161 / 192) true)
                  (Tree.witness (137 / 192) false)))
              (Tree.witness (-155 / 192) true))
            (Tree.witness (-13 / 16) true))
          (Tree.witness (-64 / 41) false))
        (Tree.witness (45 / 64) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-13 / 16) true)
          (Tree.split
            (Tree.witness (-192 / 119) false)
            (Tree.witness (-29 / 32) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (67 / 96) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (47 / 64) false)
                      (Tree.split
                        (Tree.witness (-13 / 64) true)
                        (Tree.witness (-79 / 96) true)))
                    (Tree.witness (-11 / 48) true))
                  (Tree.witness (11 / 16) false)))
              (Tree.split
                (Tree.witness (45 / 64) false)
                (Tree.split
                  (Tree.witness (-13 / 16) true)
                  (Tree.witness (133 / 192) false))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-157 / 192) true)
                  (Tree.witness (11 / 16) false))
                (Tree.split
                  (Tree.witness (-53 / 64) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (137 / 192) false)
                      (Tree.split
                        (Tree.witness (3) false)
                        (Tree.witness (-5 / 6) true)))
                    (Tree.split
                      (Tree.witness (43 / 64) false)
                      (Tree.witness (-5 / 6) true)))))
              (Tree.witness (-157 / 192) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-1 / 4) true)
              (Tree.split
                (Tree.witness (127 / 192) false)
                (Tree.split
                  (Tree.witness (-7 / 8) true)
                  (Tree.witness (31 / 48) false))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-55 / 64) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (61 / 96) false))
                (Tree.witness (-23 / 96) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-173 / 192) true)
                  (Tree.witness (31 / 48) false))
                (Tree.witness (-169 / 192) true)))))))
    (Tree.split
      (Tree.split
        (Tree.witness (-27 / 32) true)
        (Tree.witness (45 / 64) false))
      (Tree.split
        (Tree.witness (-85 / 96) true)
        (Tree.split
          (Tree.witness (-13 / 16) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (2 / 3) false)
                (Tree.witness (-7 / 8) true))
              (Tree.witness (-29 / 32) true))
            (Tree.witness (-29 / 32) true))))))

private theorem cover3LLRRRRRLLLR : Exterior true false false (⟨(-1 / 4), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 4), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 cover3LLRRRRRLLLRTree (by decide +kernel)


private theorem cover3LLRRRRRLLL : Exterior true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 4), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover3LLRRRRRLLLL) (hr.symm ▸ cover3LLRRRRRLLLR)

private def cover3LLRRRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-32 / 21) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (-96 / 61) false)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.witness (-192 / 119) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 61) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-32 / 19) false)))
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.split
          (Tree.witness (-192 / 119) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-12 / 7) false)))
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.witness (-48 / 29) false)))

private theorem cover3LLRRRRRLLR : Exterior true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 0 cover3LLRRRRRLLRTree (by decide +kernel)


private theorem cover3LLRRRRRLL : Exterior true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover3LLRRRRRLLL) (hr.symm ▸ cover3LLRRRRRLLR)

private def cover3LLRRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (2 / 3) false)
      (Tree.split
        (Tree.witness (133 / 192) false)
        (Tree.witness (133 / 192) false)))
    (Tree.split
      (Tree.witness (115 / 192) false)
      (Tree.split
        (Tree.witness (19 / 32) false)
        (Tree.witness (39 / 64) false))))

private theorem cover3LLRRRRRLR : Exterior true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) 4 cover3LLRRRRRLRTree (by decide +kernel)


private theorem cover3LLRRRRRL : Exterior true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover3LLRRRRRLL) (hr.symm ▸ cover3LLRRRRRLR)

private def cover3LLRRRRRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-3 / 16) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-7 / 32) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-3 / 16) true)
                (Tree.witness (67 / 96) false))
              (Tree.witness (-5 / 24) true)))
          (Tree.split
            (Tree.witness (-43 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-41 / 192) true)
                      (Tree.split
                        (Tree.witness (35 / 48) false)
                        (Tree.witness (-5 / 24) true)))
                    (Tree.split
                      (Tree.witness (-5 / 24) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-41 / 48) true)
                          (Tree.witness (137 / 192) false))
                        (Tree.witness (-13 / 64) true))))
                  (Tree.witness (-43 / 192) true))
                (Tree.witness (17 / 24) false))
              (Tree.witness (-13 / 64) true))))
        (Tree.witness (-47 / 192) true)))
    (Tree.witness (-41 / 192) true))

private theorem cover3LLRRRRRRLLLL : Exterior true false false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 cover3LLRRRRRRLLLLTree (by decide +kernel)

private def cover3LLRRRRRRLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-169 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 7) true)
                (Tree.witness (-41 / 48) true))
              (Tree.witness (-7 / 8) true)))
          (Tree.witness (-35 / 192) true))
        (Tree.witness (-57 / 64) true))
      (Tree.witness (-7 / 8) true))
    (Tree.witness (-173 / 192) true))

private theorem cover3LLRRRRRRLLLRLL : Exterior true false false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (0), (1 / 4), (0), (1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (0), (1 / 4), (0), (1 / 2)⟩ : Box) 4 cover3LLRRRRRRLLLRLLTree (by decide +kernel)

private def cover3LLRRRRRRLLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (3 / 4) false)
              (Tree.split
                (Tree.witness (-12) true)
                (Tree.split
                  (Tree.witness (-13 / 64) true)
                  (Tree.witness (-167 / 192) true))))
            (Tree.witness (67 / 96) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 13) true)
              (Tree.witness (-5 / 24) true))
            (Tree.witness (-16) true)))
        (Tree.split
          (Tree.witness (35 / 48) false)
          (Tree.witness (-48) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (35 / 48) false)
                    (Tree.witness (-64 / 3) true))
                  (Tree.witness (-41 / 48) true))
                (Tree.witness (-163 / 192) true))
              (Tree.witness (-55 / 64) true))
            (Tree.witness (17 / 24) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 3) true)
                (Tree.split
                  (Tree.witness (-37 / 192) true)
                  (Tree.witness (-7 / 8) true)))
              (Tree.witness (-13 / 64) true))
            (Tree.split
              (Tree.witness (-64 / 3) true)
              (Tree.split
                (Tree.witness (-192 / 7) true)
                (Tree.split
                  (Tree.witness (-43 / 192) true)
                  (Tree.split
                    (Tree.witness (-41 / 48) true)
                    (Tree.witness (-5 / 24) true)))))))
        (Tree.split
          (Tree.split
            (Tree.witness (-169 / 192) true)
            (Tree.witness (67 / 96) false))
          (Tree.split
            (Tree.witness (-169 / 192) true)
            (Tree.split
              (Tree.witness (-64 / 3) true)
              (Tree.split
                (Tree.witness (17 / 24) false)
                (Tree.witness (-173 / 192) true)))))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 113) false)
            (Tree.witness (21 / 32) false))
          (Tree.witness (-11 / 48) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-175 / 192) true)
            (Tree.witness (21 / 32) false))
          (Tree.split
            (Tree.witness (-59 / 64) true)
            (Tree.split
              (Tree.witness (11 / 16) false)
              (Tree.witness (-16 / 9) false)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-57 / 64) true)
            (Tree.witness (127 / 192) false))
          (Tree.witness (-15 / 64) true))
        (Tree.witness (-173 / 192) true))))

private theorem cover3LLRRRRRRLLLRLR : Exterior true false false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) 4 cover3LLRRRRRRLLLRLRTree (by decide +kernel)


private theorem cover3LLRRRRRRLLLRL : Exterior true false false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (0), (1 / 4), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover3LLRRRRRRLLLRLL) (hr.symm ▸ cover3LLRRRRRRLLLRLR)

private def cover3LLRRRRRRLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-1 / 6) true)
        (Tree.split
          (Tree.witness (-19 / 96) true)
          (Tree.witness (-175 / 192) true)))
      (Tree.witness (-19 / 96) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-13 / 64) true)
              (Tree.witness (-192 / 11) true))
            (Tree.witness (-7 / 32) true))
          (Tree.witness (-192 / 5) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-13 / 64) true)
              (Tree.split
                (Tree.witness (-24) true)
                (Tree.witness (-11 / 48) true)))
            (Tree.witness (-7 / 32) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-83 / 96) true)
              (Tree.witness (-64) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-48) true)
                (Tree.witness (-175 / 192) true))
              (Tree.witness (-64) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-47 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-11 / 12) true)
              (Tree.split
                (Tree.witness (-32) true)
                (Tree.witness (-15 / 64) true)))
            (Tree.witness (-15 / 64) true)))
        (Tree.split
          (Tree.witness (-1 / 4) true)
          (Tree.split
            (Tree.witness (-173 / 192) true)
            (Tree.witness (-15 / 64) true))))))

private theorem cover3LLRRRRRRLLLRR : Exterior true false false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (3 / 4), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (3 / 4), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 cover3LLRRRRRRLLLRRTree (by decide +kernel)


private theorem cover3LLRRRRRRLLLR : Exterior true false false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (3 / 4), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover3LLRRRRRRLLLRL) (hr.symm ▸ cover3LLRRRRRRLLLRR)


private theorem cover3LLRRRRRRLLL : Exterior true false false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover3LLRRRRRRLLLL) (hr.symm ▸ cover3LLRRRRRRLLLR)

private def cover3LLRRRRRRLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-13 / 64) true)
          (Tree.witness (-167 / 192) true))
        (Tree.witness (-85 / 96) true))
      (Tree.witness (-43 / 48) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-41 / 192) true)
              (Tree.split
                (Tree.witness (192 / 65) false)
                (Tree.witness (-1 / 4) true)))
            (Tree.witness (-11 / 48) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-13 / 64) true)
                    (Tree.witness (-163 / 192) true))
                  (Tree.witness (-163 / 192) true))
                (Tree.witness (-41 / 48) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 71) false)
                  (Tree.split
                    (Tree.witness (48 / 17) false)
                    (Tree.split
                      (Tree.witness (-157 / 192) true)
                      (Tree.witness (96 / 35) false))))
                (Tree.split
                  (Tree.witness (133 / 192) false)
                  (Tree.split
                    (Tree.witness (-11 / 48) true)
                    (Tree.witness (-55 / 64) true)))))
            (Tree.split
              (Tree.witness (-19 / 96) true)
              (Tree.split
                (Tree.witness (96 / 35) false)
                (Tree.witness (-15 / 64) true)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-37 / 192) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-7 / 8) true))
              (Tree.split
                (Tree.witness (192 / 65) false)
                (Tree.witness (-7 / 32) true)))
            (Tree.split
              (Tree.witness (-7 / 32) true)
              (Tree.split
                (Tree.witness (32 / 11) false)
                (Tree.witness (-1 / 4) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-169 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (48 / 17) false)
                    (Tree.witness (-55 / 64) true))
                  (Tree.witness (-83 / 96) true))
                (Tree.witness (-167 / 192) true)))
            (Tree.split
              (Tree.witness (-169 / 192) true)
              (Tree.split
                (Tree.witness (96 / 35) false)
                (Tree.split
                  (Tree.witness (-7 / 32) true)
                  (Tree.witness (-173 / 192) true)))))))
      (Tree.split
        (Tree.witness (-23 / 96) true)
        (Tree.split
          (Tree.witness (-1 / 4) true)
          (Tree.witness (-173 / 192) true)))))

private theorem cover3LLRRRRRRLLRLL : Exterior true false false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 cover3LLRRRRRRLLRLLTree (by decide +kernel)

private def cover3LLRRRRRRLLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-37 / 192) true)
    (Tree.split
      (Tree.split
        (Tree.witness (-7 / 32) true)
        (Tree.split
          (Tree.witness (-15 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-55 / 64) true)
              (Tree.split
                (Tree.witness (192 / 71) false)
                (Tree.witness (-23 / 96) true)))
            (Tree.witness (-43 / 192) true))))
      (Tree.witness (-49 / 192) true)))

private theorem cover3LLRRRRRRLLRLR : Exterior true false false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (3 / 4), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (3 / 4), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 cover3LLRRRRRRLLRLRTree (by decide +kernel)


private theorem cover3LLRRRRRRLLRL : Exterior true false false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (3 / 4), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover3LLRRRRRRLLRLL) (hr.symm ▸ cover3LLRRRRRRLLRLR)

private def cover3LLRRRRRRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-175 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-7 / 8) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (35 / 48) false)
                    (Tree.witness (-41 / 48) true))
                  (Tree.witness (-55 / 64) true)))
              (Tree.split
                (Tree.witness (-7 / 8) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-96) true)
                    (Tree.witness (-161 / 192) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-41 / 192) true)
                      (Tree.witness (-43 / 48) true))
                    (Tree.witness (-43 / 48) true)))))
            (Tree.witness (-169 / 192) true))
          (Tree.witness (-169 / 192) true))
        (Tree.witness (-43 / 48) true)))
    (Tree.split
      (Tree.witness (-173 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-41 / 48) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 5) true)
                    (Tree.split
                      (Tree.witness (96 / 37) false)
                      (Tree.witness (-83 / 96) true)))
                  (Tree.split
                    (Tree.witness (-43 / 192) true)
                    (Tree.witness (-169 / 192) true))))
              (Tree.split
                (Tree.witness (-41 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-5 / 24) true)
                    (Tree.split
                      (Tree.witness (-43 / 192) true)
                      (Tree.witness (-192) true)))
                  (Tree.witness (-23 / 96) true))))
            (Tree.split
              (Tree.witness (-83 / 96) true)
              (Tree.split
                (Tree.witness (-175 / 192) true)
                (Tree.split
                  (Tree.witness (-96) true)
                  (Tree.witness (-175 / 192) true)))))
          (Tree.split
            (Tree.split
              (Tree.witness (-83 / 96) true)
              (Tree.split
                (Tree.witness (-175 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-41 / 192) true)
                      (Tree.witness (-57 / 64) true))
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-175 / 192) true))))
            (Tree.witness (-59 / 64) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-23 / 96) true)
            (Tree.witness (-23 / 24) true))
          (Tree.witness (-23 / 24) true)))))

private theorem cover3LLRRRRRRLLRR : Exterior true false false (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 cover3LLRRRRRRLLRRTree (by decide +kernel)


private theorem cover3LLRRRRRRLLR : Exterior true false false (⟨(-1 / 4), (0), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 4), (0), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover3LLRRRRRRLLRL) (hr.symm ▸ cover3LLRRRRRRLLRR)


private theorem cover3LLRRRRRRLL : Exterior true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 4), (0), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover3LLRRRRRRLLL) (hr.symm ▸ cover3LLRRRRRRLLR)

private def cover3LLRRRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-23 / 96) true)
      (Tree.split
        (Tree.witness (-12 / 7) false)
        (Tree.split
          (Tree.witness (-185 / 192) true)
          (Tree.witness (-47 / 192) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-32 / 19) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (-49 / 192) true))
      (Tree.split
        (Tree.witness (-96 / 55) false)
        (Tree.witness (-31 / 32) true))))

private theorem cover3LLRRRRRRLR : Exterior true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 0 cover3LLRRRRRRLRTree (by decide +kernel)


private theorem cover3LLRRRRRRL : Exterior true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover3LLRRRRRRLL) (hr.symm ▸ cover3LLRRRRRRLR)

private def cover3LLRRRRRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (139 / 192) false)
          (Tree.witness (31 / 48) false))
        (Tree.witness (125 / 192) false))
      (Tree.split
        (Tree.split
          (Tree.witness (96 / 35) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (192 / 73) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (17 / 24) false)
          (Tree.witness (21 / 32) false))
        (Tree.witness (21 / 32) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 5) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-15 / 64) true)
              (Tree.witness (-32) true))
            (Tree.split
              (Tree.witness (-47 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (131 / 192) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (2 / 3) false)
                          (Tree.witness (-47 / 192) true))
                        (Tree.witness (-11 / 12) true)))
                    (Tree.split
                      (Tree.witness (2 / 3) false)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (-23 / 24) true))))
                  (Tree.witness (31 / 48) false))
                (Tree.split
                  (Tree.witness (-11 / 48) true)
                  (Tree.witness (192 / 85) false))))))
        (Tree.witness (192 / 79) false))))

private theorem cover3LLRRRRRRRLL : Exterior true false false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 1 cover3LLRRRRRRRLLTree (by decide +kernel)

private def cover3LLRRRRRRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (8 / 3) false)
          (Tree.witness (192 / 73) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (61 / 96) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (65 / 96) false)
              (Tree.split
                (Tree.witness (-47 / 192) true)
                (Tree.split
                  (Tree.witness (8 / 3) false)
                  (Tree.witness (-1638027 / 6250000) true)))))))
      (Tree.split
        (Tree.witness (32 / 11) false)
        (Tree.witness (119 / 192) false)))
    (Tree.split
      (Tree.split
        (Tree.witness (8 / 3) false)
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.witness (96 / 37) false)))

private theorem cover3LLRRRRRRRLRL : Exterior true false false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 2 cover3LLRRRRRRRLRLTree (by decide +kernel)

private def cover3LLRRRRRRRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (133 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-96) true)
                (Tree.split
                  (Tree.witness (133 / 192) false)
                  (Tree.split
                    (Tree.witness (192 / 73) false)
                    (Tree.witness (-167 / 192) true))))
              (Tree.witness (137 / 192) false)))
          (Tree.split
            (Tree.witness (11 / 16) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-48) true)
                (Tree.witness (-167 / 192) true))
              (Tree.witness (133 / 192) false))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-161 / 192) true)
              (Tree.witness (8 / 3) false))
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 23) false)
                (Tree.witness (-167 / 192) true))
              (Tree.witness (96 / 35) false)))
          (Tree.witness (-163 / 192) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (41 / 64) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (127 / 192) false)
                  (Tree.split
                    (Tree.witness (-47 / 192) true)
                    (Tree.witness (-11 / 12) true)))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (61 / 96) false)))
          (Tree.witness (43 / 64) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-29 / 32) true)
              (Tree.witness (121 / 192) false))
            (Tree.split
              (Tree.witness (-11 / 12) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (31 / 48) false)
                  (Tree.witness (-173 / 192) true))
                (Tree.witness (41 / 64) false))))
          (Tree.witness (-59 / 64) true))))
    (Tree.split
      (Tree.witness (64 / 25) false)
      (Tree.witness (61 / 96) false)))

private theorem cover3LLRRRRRRRLRRL : Exterior true false false (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (1), (0), (1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 3 cover3LLRRRRRRRLRRLTree (by decide +kernel)

private def cover3LLRRRRRRRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 25) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 5) true)
                (Tree.split
                  (Tree.witness (-64) true)
                  (Tree.witness (-173 / 192) true)))
              (Tree.witness (-96) true))
            (Tree.witness (192) true)))
        (Tree.split
          (Tree.witness (192 / 77) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-85 / 96) true)
              (Tree.witness (48 / 19) false))
            (Tree.split
              (Tree.witness (-55 / 64) true)
              (Tree.witness (48 / 19) false)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-47 / 192) true)
              (Tree.split
                (Tree.witness (64 / 25) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-175 / 192) true)
              (Tree.witness (43 / 64) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-49 / 192) true)
                    (Tree.witness (-181 / 192) true))
                  (Tree.witness (-181 / 192) true))
                (Tree.witness (-91 / 96) true))
              (Tree.split
                (Tree.witness (192 / 83) false)
                (Tree.split
                  (Tree.witness (-49 / 192) true)
                  (Tree.witness (-175 / 192) true))))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-175 / 192) true)
              (Tree.split
                (Tree.witness (48 / 19) false)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-15 / 16) true))))
            (Tree.split
              (Tree.witness (-1 / 4) true)
              (Tree.split
                (Tree.witness (48 / 19) false)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.witness (-59 / 64) true))))
    (Tree.split
      (Tree.witness (192 / 73) false)
      (Tree.split
        (Tree.witness (192 / 85) false)
        (Tree.split
          (Tree.witness (192 / 77) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 77) false)
                (Tree.witness (-59 / 64) true))
              (Tree.witness (61 / 96) false))
            (Tree.witness (16 / 7) false))))))

private theorem cover3LLRRRRRRRLRRR : Exterior true false false (⟨(-1 / 4), (0), (-1 / 4), (0), (3 / 4), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 4), (0), (-1 / 4), (0), (3 / 4), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 3 cover3LLRRRRRRRLRRRTree (by decide +kernel)


private theorem cover3LLRRRRRRRLRR : Exterior true false false (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 4), (0), (-1 / 4), (0), (3 / 4), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover3LLRRRRRRRLRRL) (hr.symm ▸ cover3LLRRRRRRRLRRR)


private theorem cover3LLRRRRRRRLR : Exterior true false false (⟨(-1 / 4), (0), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 4), (0), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover3LLRRRRRRRLRL) (hr.symm ▸ cover3LLRRRRRRRLRR)


private theorem cover3LLRRRRRRRL : Exterior true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 4), (0), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover3LLRRRRRRRLL) (hr.symm ▸ cover3LLRRRRRRRLR)

private def cover3LLRRRRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (121 / 192) false)
            (Tree.witness (-32 / 17) false))
          (Tree.witness (37 / 64) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-49 / 192) true)
                    (Tree.witness (59 / 96) false))
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-25 / 96) true))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.witness (59 / 96) false))))
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (39 / 64) false)
                  (Tree.split
                    (Tree.witness (-31 / 32) true)
                    (Tree.witness (115 / 192) false))))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-61 / 64) true)
                    (Tree.witness (19 / 32) false))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-31 / 32) true)))
            (Tree.witness (-64 / 35) false))
          (Tree.witness (113 / 192) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (5 / 8) false))
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-191 / 192) true)))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.witness (5 / 8) false)
              (Tree.split
                (Tree.witness (-7 / 24) true)
                (Tree.split
                  (Tree.witness (59 / 96) false)
                  (Tree.split
                    (Tree.witness (-61 / 64) true)
                    (Tree.witness (59 / 96) false)))))
            (Tree.witness (-59 / 192) true))))))

private theorem cover3LLRRRRRRRR : Exterior true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 0 cover3LLRRRRRRRRTree (by decide +kernel)


private theorem cover3LLRRRRRRR : Exterior true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (0), (1)⟩ : Box) 4 = (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (0), (1)⟩ : Box) 4 = (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover3LLRRRRRRRL) (hr.symm ▸ cover3LLRRRRRRRR)


private theorem cover3LLRRRRRR : Exterior true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover3LLRRRRRRL) (hr.symm ▸ cover3LLRRRRRRR)


private theorem cover3LLRRRRR : Exterior true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover3LLRRRRRL) (hr.symm ▸ cover3LLRRRRRR)


private theorem cover3LLRRRR : Exterior true false false (⟨(-1 / 2), (0), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (0), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover3LLRRRRL) (hr.symm ▸ cover3LLRRRRR)

public theorem cover3LLRRRR_checked : Exterior true false false (⟨(-1 / 2), (0), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := cover3LLRRRR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (1 / 4), (33 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRLTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRL_checked : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (1 / 4), (33 / 128)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-50000000 / 38852541) false)))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (33 / 128), (67 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLRRTree : Tree :=
  (Tree.split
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
                  (Tree.witness (-50000000 / 38852541) false))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-50000000 / 38852541) false)))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.witness (-192 / 149) false)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-50000000 / 38852541) false)))))
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-50000000 / 38852541) false))))))))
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
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (5 / 32) false)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 149) false)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-1638027 / 6250000) true)))))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.witness (15679283 / 100000000) false))))))
          (Tree.witness (15679283 / 100000000) false)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLRR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (67 / 256), (17 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLRR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLR_checked : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRLLLLTree : Tree :=
  (Tree.witness (-50000000 / 18699419) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRLLLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRLLLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-50000000 / 38852541) false)
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-50000000 / 18699419) true)))))
            (Tree.witness (-48 / 37) false))
          (Tree.witness (-50000000 / 18699419) true)))
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (25000000 / 5300587) true)))
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.split
                        (Tree.witness (-50000000 / 38852541) false)
                        (Tree.witness (-9 / 32) true)))))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-9 / 32) true)
                    (Tree.witness (-50000000 / 18699419) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-9 / 32) true)))
                    (Tree.witness (-60607241 / 100000000) true)))))
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-50000000 / 38852541) false)
                          (Tree.witness (-60607241 / 100000000) true))
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.split
                        (Tree.witness (-50000000 / 38852541) false)
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.witness (-50000000 / 38852541) false)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-53 / 192) true)
                    (Tree.witness (-50000000 / 18699419) true))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-9 / 32) true))
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.witness (-60607241 / 100000000) true))))))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (-50000000 / 38852541) false))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRLLLRLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (17 / 32), (35 / 64), (9 / 16), (37 / 64), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (17 / 32), (35 / 64), (9 / 16), (37 / 64), (1 / 4), (9 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRLLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRLLLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-50000000 / 38852541) false)
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-50000000 / 38852541) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.split
                        (Tree.witness (-50000000 / 38852541) false)
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.witness (-50000000 / 38852541) false)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-53 / 192) true)
                    (Tree.witness (-50000000 / 18699419) true))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-192 / 149) false)
                          (Tree.witness (-60607241 / 100000000) true))
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-48 / 37) false))))))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.split
                  (Tree.witness (-192 / 71) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-50000000 / 38852541) false)
                          (Tree.witness (-60607241 / 100000000) true))
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.split
                        (Tree.witness (-48 / 37) false)
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.witness (-50000000 / 38852541) false))))))
          (Tree.witness (-50000000 / 18699419) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRLLLRLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRLLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRLLLRL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (17 / 32), (35 / 64), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (17 / 32), (35 / 64), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 3 = (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (17 / 32), (35 / 64), (9 / 16), (37 / 64), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (17 / 32), (35 / 64), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 3 = (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (17 / 32), (35 / 64), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRLLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRLLLRRTree : Tree :=
  (Tree.witness (-50000000 / 18699419) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRLLLRR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (35 / 64), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (35 / 64), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRLLLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 2 = (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (17 / 32), (35 / 64), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 2 = (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (35 / 64), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRLLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 1 = (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 1 = (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRLLRLTree : Tree :=
  (Tree.witness (-50000000 / 18699419) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRLLRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRLLRRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-60607241 / 100000000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-9 / 32) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-53 / 192) true)))
          (Tree.witness (-50000000 / 18699419) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-13 / 48) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRLLRRLL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (17 / 32), (35 / 64), (9 / 16), (37 / 64), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (17 / 32), (35 / 64), (9 / 16), (37 / 64), (1 / 4), (9 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRLLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRLLRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-60607241 / 100000000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-53 / 192) true))
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (-13 / 48) true)))
          (Tree.witness (-50000000 / 18699419) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-13 / 48) true)
                    (Tree.witness (-192 / 71) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-53 / 192) true)))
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
                    (Tree.witness (-13 / 48) true)
                    (Tree.witness (-192 / 71) true))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-53 / 192) true))
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.witness (-60607241 / 100000000) true)))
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
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-60607241 / 100000000) true)))))
          (Tree.witness (-50000000 / 18699419) true))
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRLLRRLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRLLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRLLRRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (17 / 32), (35 / 64), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (17 / 32), (35 / 64), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (17 / 32), (35 / 64), (9 / 16), (37 / 64), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (17 / 32), (35 / 64), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (17 / 32), (35 / 64), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRLLRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRLLRRRTree : Tree :=
  (Tree.witness (-60607241 / 100000000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRLLRRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (35 / 64), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (35 / 64), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRLLRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 2 = (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (17 / 32), (35 / 64), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 2 = (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (35 / 64), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRLLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 1 = (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 1 = (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 0 = (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 0 = (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-50000000 / 18699419) true)
    (Tree.split
      (Tree.witness (-53 / 192) true)
      (Tree.witness (-192 / 71) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRLRL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (-55 / 192) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-55 / 192) true)
                (Tree.split
                  (Tree.witness (-9 / 32) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-53 / 192) true)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-1638027 / 6250000) true)))))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-9 / 32) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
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
                      (Tree.witness (-53 / 192) true)
                      (Tree.split
                        (Tree.witness (-9 / 32) true)
                        (Tree.witness (-60607241 / 100000000) true)))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-13 / 48) true)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.split
                          (Tree.witness (-53 / 192) true)
                          (Tree.witness (-60607241 / 100000000) true))))
                    (Tree.witness (-1638027 / 6250000) true)))))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-53 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))))))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-19 / 64) true))
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-7 / 24) true)))
                (Tree.witness (-50000000 / 18699419) true)))
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 71) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-9 / 32) true)))
                (Tree.witness (-50000000 / 18699419) true))))
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRLRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRLR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) 0 = (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) 0 = (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (5 / 16)⟩ : Box) 4 = (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (5 / 16)⟩ : Box) 4 = (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (5 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-50000000 / 18699419) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.split
                      (Tree.witness (-50000000 / 38852541) false)
                      (Tree.split
                        (Tree.witness (-192 / 71) true)
                        (Tree.split
                          (Tree.split
                            (Tree.split
                              (Tree.witness (-50000000 / 38852541) false)
                              (Tree.witness (-1638027 / 6250000) true))
                            (Tree.split
                              (Tree.witness (-50000000 / 38852541) false)
                              (Tree.witness (-1638027 / 6250000) true)))
                          (Tree.witness (-50000000 / 38852541) false)))))
                  (Tree.witness (-48 / 37) false))
                (Tree.witness (-50000000 / 18699419) true)))))
        (Tree.witness (-50000000 / 38852541) false))
      (Tree.witness (-50000000 / 18699419) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRRLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRRLRLTree : Tree :=
  (Tree.witness (-50000000 / 18699419) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRRLRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRRLRRLLLTree : Tree :=
  (Tree.witness (-59 / 96) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRRLRRLLL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRRLRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRRLRRLLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-192 / 71) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-59 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-48 / 37) false)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.split
                      (Tree.witness (-192 / 149) false)
                      (Tree.witness (-60607241 / 100000000) true)))
                  (Tree.witness (-48 / 37) false))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-17 / 64) true)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-13 / 48) true))
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-13 / 48) true)))
                (Tree.witness (-60607241 / 100000000) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 149) false)
                      (Tree.witness (-59 / 96) true))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-48 / 37) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-48 / 37) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-17 / 64) true))
                (Tree.witness (-192 / 71) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-13 / 48) true))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-59 / 96) true))))))
      (Tree.witness (-48 / 37) false)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRRLRRLLRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-3 / 8), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-3 / 8), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRRLRRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRRLRRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-50000000 / 18699419) true)))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-60607241 / 100000000) true)))))
        (Tree.witness (29 / 192) false))
      (Tree.witness (-50000000 / 18699419) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true)))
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
              (Tree.witness (-59 / 96) true))
            (Tree.witness (15679283 / 100000000) false))))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRRLRRLLRR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-25 / 64), (-3 / 8), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-25 / 64), (-3 / 8), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRRLRRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRRLRRLLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 0 = (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-3 / 8), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 0 = (⟨(-21 / 128), (-5 / 32), (-25 / 64), (-3 / 8), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRRLRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRRLRRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRRLRRLL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (1 / 4), (9 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (1 / 4), (9 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (1 / 4), (9 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRRLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRRLRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRRLRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (15679283 / 100000000) false)
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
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
                    (Tree.witness (-50000000 / 38852541) false)))
                (Tree.witness (29 / 192) false)))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-50000000 / 38852541) false)))
      (Tree.witness (29 / 192) false)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRRLRRLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRRLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRRLRRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (17 / 32), (35 / 64), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (17 / 32), (35 / 64), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (17 / 32), (35 / 64), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (17 / 32), (35 / 64), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRRLRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRRLRRRTree : Tree :=
  (Tree.witness (-192 / 149) false)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRRLRRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (35 / 64), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (35 / 64), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRRLRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 2 = (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (17 / 32), (35 / 64), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 2 = (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (35 / 64), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRRLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 1 = (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 1 = (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRRL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 0 = (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 0 = (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-50000000 / 18699419) true)
    (Tree.split
      (Tree.witness (-13 / 48) true)
      (Tree.witness (-50000000 / 18699419) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRRRL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRRRRLTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRRRRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRRRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-53 / 192) true)
                    (Tree.witness (-60607241 / 100000000) true))))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.witness (-13 / 48) true)
                    (Tree.witness (-48 / 37) false))))
              (Tree.witness (-1638027 / 6250000) true)))))
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-13 / 48) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-39 / 64) true)
                      (Tree.witness (-13 / 48) true))
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-1638027 / 6250000) true))))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRRRRRLL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (5 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRRRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-192 / 149) false))))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-50000000 / 38852541) false))))
              (Tree.witness (-1638027 / 6250000) true)))))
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
                    (Tree.witness (-13 / 48) true)
                    (Tree.witness (-59 / 96) true)))
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.witness (-119 / 192) true)))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (29 / 192) false)
              (Tree.witness (-1638027 / 6250000) true))))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRRRRRLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRRRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRRRRRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (17 / 32), (35 / 64), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (17 / 32), (35 / 64), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (17 / 32), (35 / 64), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (17 / 32), (35 / 64), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRRRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 71) true)
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-9 / 32) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-9 / 32) true)))
            (Tree.witness (-50000000 / 18699419) true))))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-96 / 35) true))
            (Tree.witness (-50000000 / 18699419) true))))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRRRRRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (35 / 64), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (35 / 64), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRRRRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 2 = (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (17 / 32), (35 / 64), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 2 = (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (35 / 64), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRRRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 1 = (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 1 = (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRRR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 0 = (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 0 = (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 4 = (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 4 = (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 3 = (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 3 = (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRRR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRR_checked : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRR
private def cover7LLRLRRRRLRRRLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (96 / 61) false)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (48 / 31) false)))
      (Tree.witness (-1638027 / 6250000) true))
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
                  (Tree.witness (7 / 64) false))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-1638027 / 6250000) true)))))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover7LLRLRRRRLRRRLLLLLL : Exterior false false false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 3 cover7LLRLRRRRLRRRLLLLLLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRLLLLLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 35) false)
          (Tree.witness (-5 / 16) true))
        (Tree.witness (-64 / 45) false)))
    (Tree.split
      (Tree.witness (64 / 41) false)
      (Tree.split
        (Tree.witness (32 / 21) false)
        (Tree.split
          (Tree.witness (-192 / 137) false)
          (Tree.witness (96 / 61) false)))))

private theorem cover7LLRLRRRRLRRRLLLLLRLLL : Exterior false false false (⟨(-1 / 4), (-3 / 16), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 4), (-3 / 16), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 1 cover7LLRLRRRRLRRRLLLLLRLLLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRLLLLLRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-55 / 192) true)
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
                      (Tree.split
                        (Tree.witness (-55 / 192) true)
                        (Tree.split
                          (Tree.split
                            (Tree.split
                              (Tree.witness (-24 / 17) false)
                              (Tree.split
                                (Tree.witness (-7 / 24) true)
                                (Tree.split
                                  (Tree.witness (32 / 21) false)
                                  (Tree.witness (-24 / 17) false))))
                            (Tree.witness (-19 / 64) true))
                          (Tree.split
                            (Tree.split
                              (Tree.witness (-55 / 192) true)
                              (Tree.witness (11 / 96) false))
                            (Tree.witness (-29 / 96) true))))))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-55 / 192) true)))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 137) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-192 / 139) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-24 / 17) false)
                  (Tree.witness (-29 / 96) true))
                (Tree.split
                  (Tree.witness (-24 / 17) false)
                  (Tree.witness (-59 / 192) true)))
              (Tree.witness (-32 / 23) false))))
        (Tree.witness (-61 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 137) false)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 137) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-32 / 23) false))))
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover7LLRLRRRRLRRRLLLLLRLLRL : Exterior false false false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (3 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (3 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 2 cover7LLRLRRRRLRRRLLLLLRLLRLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRLLLLLRLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (64 / 41) false)
        (Tree.split
          (Tree.split
            (Tree.witness (4) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (4) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 47) true)
                      (Tree.split
                        (Tree.witness (4) true)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-64 / 45) false)
                            (Tree.split
                              (Tree.split
                                (Tree.witness (11 / 96) false)
                                (Tree.witness (-24 / 17) false))
                              (Tree.witness (192 / 47) true)))
                          (Tree.witness (4) true))))
                    (Tree.witness (96 / 23) true)))
                (Tree.witness (192 / 47) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 21) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 127) false)
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-64 / 45) false)
                            (Tree.witness (7 / 64) false))
                          (Tree.witness (192 / 125) false))
                        (Tree.split
                          (Tree.witness (7 / 64) false)
                          (Tree.witness (-55 / 192) true))))
                    (Tree.witness (4) true)))
                (Tree.witness (48 / 31) false))))
          (Tree.witness (96 / 23) true)))
      (Tree.witness (4) true))
    (Tree.split
      (Tree.split
        (Tree.witness (3 / 2) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 127) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-53 / 192) true)
                    (Tree.witness (32 / 21) false))
                  (Tree.split
                    (Tree.witness (7 / 64) false)
                    (Tree.split
                      (Tree.witness (7 / 64) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (7 / 64) false)
                          (Tree.witness (4) true))
                        (Tree.witness (7 / 64) false)))))
                (Tree.witness (32 / 21) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-96 / 67) false)))
                  (Tree.witness (5 / 48) false))
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.witness (192 / 47) true)
            (Tree.split
              (Tree.witness (4) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 21) false)
                  (Tree.witness (11 / 96) false))
                (Tree.witness (4) true))))))
      (Tree.witness (48 / 31) false)))

private theorem cover7LLRLRRRRLRRRLLLLLRLLRRL : Exterior false false false (⟨(-3 / 16), (-1 / 8), (-3 / 16), (-1 / 8), (5 / 8), (11 / 16), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-3 / 16), (-1 / 8), (-3 / 16), (-1 / 8), (5 / 8), (11 / 16), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 3 cover7LLRLRRRRLRRRLLLLLRLLRRLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRLLLLLRLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-24 / 17) false)
        (Tree.split
          (Tree.witness (192 / 47) true)
          (Tree.witness (-32 / 23) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 137) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-192 / 137) false)
                        (Tree.witness (192 / 49) true))
                      (Tree.witness (-64 / 45) false))
                    (Tree.witness (-32 / 23) false))
                  (Tree.split
                    (Tree.witness (4) true)
                    (Tree.witness (-192 / 137) false))))
              (Tree.witness (32 / 21) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 137) false)
                (Tree.split
                  (Tree.witness (-64 / 45) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 49) true)
                      (Tree.witness (-96 / 67) false))
                    (Tree.witness (-192 / 137) false))))
              (Tree.split
                (Tree.witness (192 / 125) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-7 / 24) true)
                    (Tree.witness (-64 / 45) false))
                  (Tree.witness (32 / 21) false)))))
          (Tree.witness (-24 / 17) false))
        (Tree.split
          (Tree.witness (4) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-137 / 192) true)
              (Tree.witness (4) true))
            (Tree.witness (-96 / 67) false)))))
    (Tree.witness (64 / 43) false))

private theorem cover7LLRLRRRRLRRRLLLLLRLLRRRL : Exterior false false false (⟨(-3 / 16), (-1 / 8), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-1), (-15 / 16), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-3 / 16), (-1 / 8), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-1), (-15 / 16), (1 / 2), (5 / 8)⟩ : Box) 4 cover7LLRLRRRRLRRRLLLLLRLLRRRLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRLLLLLRLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-96 / 67) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 45) false)
              (Tree.split
                (Tree.witness (3 / 2) false)
                (Tree.split
                  (Tree.witness (-7 / 24) true)
                  (Tree.split
                    (Tree.witness (32 / 21) false)
                    (Tree.witness (-96 / 67) false)))))
            (Tree.split
              (Tree.witness (-64 / 45) false)
              (Tree.split
                (Tree.witness (-96 / 67) false)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-55 / 192) true)
                    (Tree.witness (-64 / 45) false))))))
          (Tree.witness (-192 / 137) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 45) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (4) true)
                      (Tree.split
                        (Tree.witness (-139 / 192) true)
                        (Tree.witness (4) true)))
                    (Tree.witness (-23 / 32) true))
                  (Tree.witness (-139 / 192) true)))
              (Tree.witness (192 / 49) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 45) false)
                (Tree.split
                  (Tree.witness (-192 / 133) false)
                  (Tree.witness (-23 / 32) true)))
              (Tree.witness (64 / 43) false)))
          (Tree.witness (-64 / 45) false))))
    (Tree.split
      (Tree.witness (32 / 21) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-29 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 67) false)
              (Tree.witness (-61 / 192) true))
            (Tree.witness (-7 / 24) true)))
        (Tree.witness (192 / 127) false))))

private theorem cover7LLRLRRRRLRRRLLLLLRLLRRRR : Exterior false false false (⟨(-3 / 16), (-1 / 8), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-15 / 16), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-3 / 16), (-1 / 8), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-15 / 16), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 4 cover7LLRLRRRRLRRRLLLLLRLLRRRRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRLLLLLRLLRRR : Exterior false false false (⟨(-3 / 16), (-1 / 8), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 3 = (⟨(-3 / 16), (-1 / 8), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-1), (-15 / 16), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 3 = (⟨(-3 / 16), (-1 / 8), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-15 / 16), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-3 / 16), (-1 / 8), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 3 (hl.symm ▸ cover7LLRLRRRRLRRRLLLLLRLLRRRL) (hr.symm ▸ cover7LLRLRRRRLRRRLLLLLRLLRRRR)


private theorem cover7LLRLRRRRLRRRLLLLLRLLRR : Exterior false false false (⟨(-3 / 16), (-1 / 8), (-3 / 16), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-3 / 16), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 2 = (⟨(-3 / 16), (-1 / 8), (-3 / 16), (-1 / 8), (5 / 8), (11 / 16), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-3 / 16), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 2 = (⟨(-3 / 16), (-1 / 8), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-3 / 16), (-1 / 8), (-3 / 16), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 2 (hl.symm ▸ cover7LLRLRRRRLRRRLLLLLRLLRRL) (hr.symm ▸ cover7LLRLRRRRLRRRLLLLLRLLRRR)


private theorem cover7LLRLRRRRLRRRLLLLLRLLR : Exterior false false false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 1 = (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (3 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 1 = (⟨(-3 / 16), (-1 / 8), (-3 / 16), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 1 (hl.symm ▸ cover7LLRLRRRRLRRRLLLLLRLLRL) (hr.symm ▸ cover7LLRLRRRRLRRRLLLLLRLLRR)


private theorem cover7LLRLRRRRLRRRLLLLLRLL : Exterior false false false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 0 = (⟨(-1 / 4), (-3 / 16), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 0 = (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 0 (hl.symm ▸ cover7LLRLRRRRLRRRLLLLLRLLL) (hr.symm ▸ cover7LLRLRRRRLRRRLLLLLRLLR)

private def cover7LLRLRRRRLRRRLLLLLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (96 / 61) false)
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.witness (48 / 31) false)))

private theorem cover7LLRLRRRRLRRRLLLLLRLR : Exterior false false false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 0 cover7LLRLRRRRLRRRLLLLLRLRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRLLLLLRL : Exterior false false false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (1 / 2), (3 / 4)⟩ : Box) 4 = (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (1 / 2), (3 / 4)⟩ : Box) 4 = (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (1 / 2), (3 / 4)⟩ : Box) 4 (hl.symm ▸ cover7LLRLRRRRLRRRLLLLLRLL) (hr.symm ▸ cover7LLRLRRRRLRRRLLLLLRLR)

private def cover7LLRLRRRRLRRRLLLLLRRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.split
        (Tree.witness (32 / 21) false)
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.witness (-16 / 11) false)))

private theorem cover7LLRLRRRRLRRRLLLLLRRLL : Exterior false false false (⟨(-1 / 4), (-3 / 16), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 4), (-3 / 16), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) 1 cover7LLRLRRRRLRRRLLLLLRRLLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRLLLLLRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (3 / 2) false))
            (Tree.split
              (Tree.witness (-53 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 127) false)
                  (Tree.witness (19 / 192) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (7 / 64) false)
                    (Tree.witness (32 / 21) false))
                  (Tree.witness (7 / 64) false)))))
          (Tree.witness (-7 / 24) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (3 / 32) false))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 67) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (7 / 64) false)
                    (Tree.witness (-7 / 24) true))
                  (Tree.witness (7 / 64) false))
                (Tree.witness (-24 / 17) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-64 / 45) false)
                      (Tree.witness (5 / 48) false))
                    (Tree.split
                      (Tree.witness (3 / 2) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (7 / 64) false)
                          (Tree.witness (-96 / 67) false))
                        (Tree.witness (64 / 43) false))))
                  (Tree.split
                    (Tree.witness (5 / 48) false)
                    (Tree.split
                      (Tree.witness (-16 / 11) false)
                      (Tree.witness (5 / 48) false))))
                (Tree.witness (-64 / 45) false))))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (32 / 21) false))
            (Tree.split
              (Tree.witness (-29 / 96) true)
              (Tree.split
                (Tree.witness (3 / 2) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-16 / 11) false)
                    (Tree.witness (192 / 125) false))
                  (Tree.split
                    (Tree.witness (-192 / 133) false)
                    (Tree.witness (-19 / 64) true)))))))
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 67) false)
            (Tree.split
              (Tree.witness (19 / 192) false)
              (Tree.split
                (Tree.witness (19 / 192) false)
                (Tree.witness (-96 / 67) false))))
          (Tree.split
            (Tree.witness (-7 / 24) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 133) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-1638027 / 6250000) true)))))))))

private theorem cover7LLRLRRRRLRRRLLLLLRRLR : Exterior false false false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) 1 cover7LLRLRRRRLRRRLLLLLRRLRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRLLLLLRRL : Exterior false false false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) 0 = (⟨(-1 / 4), (-3 / 16), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) 0 = (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) 0 (hl.symm ▸ cover7LLRLRRRRLRRRLLLLLRRLL) (hr.symm ▸ cover7LLRLRRRRLRRRLLLLLRRLR)

private def cover7LLRLRRRRLRRRLLLLLRRRTree : Tree :=
  (Tree.witness (-5 / 16) true)

private theorem cover7LLRLRRRRLRRRLLLLLRRR : Exterior false false false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 0 cover7LLRLRRRRLRRRLLLLLRRRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRLLLLLRR : Exterior false false false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 4 = (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 4 = (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 4 (hl.symm ▸ cover7LLRLRRRRLRRRLLLLLRRL) (hr.symm ▸ cover7LLRLRRRRLRRRLLLLLRRR)


private theorem cover7LLRLRRRRLRRRLLLLLR : Exterior false false false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 3 = (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 3 = (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 3 (hl.symm ▸ cover7LLRLRRRRLRRRLLLLLRL) (hr.symm ▸ cover7LLRLRRRRLRRRLLLLLRR)


private theorem cover7LLRLRRRRLRRRLLLLL : Exterior false false false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 2 = (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 2 = (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 2 (hl.symm ▸ cover7LLRLRRRRLRRRLLLLLL) (hr.symm ▸ cover7LLRLRRRRLRRRLLLLLR)

private def cover7LLRLRRRRLRRRLLLLRLTree : Tree :=
  (Tree.witness (32 / 21) false)

private theorem cover7LLRLRRRRLRRRLLLLRL : Exterior false false false (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (1 / 2), (5 / 8), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (1 / 2), (5 / 8), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 3 cover7LLRLRRRRLRRRLLLLRLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRLLLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192 / 47) true)
      (Tree.split
        (Tree.split
          (Tree.witness (96 / 23) true)
          (Tree.split
            (Tree.witness (96 / 23) true)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 49) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (4) true)
                    (Tree.split
                      (Tree.witness (4) true)
                      (Tree.split
                        (Tree.witness (-71 / 96) true)
                        (Tree.witness (4) true))))
                  (Tree.witness (96 / 23) true)))
              (Tree.witness (4) true))))
        (Tree.witness (48 / 11) true)))
    (Tree.witness (192 / 47) true))

private theorem cover7LLRLRRRRLRRRLLLLRRL : Exterior false false false (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (5 / 8), (3 / 4), (-1), (-7 / 8), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (5 / 8), (3 / 4), (-1), (-7 / 8), (1 / 2), (3 / 4)⟩ : Box) 4 cover7LLRLRRRRLRRRLLLLRRLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRLLLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (16 / 11) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 131) false)
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 43) false)
                (Tree.split
                  (Tree.witness (5 / 48) false)
                  (Tree.witness (96 / 25) true)))
              (Tree.witness (32 / 21) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (3 / 2) false)
                    (Tree.witness (-24 / 17) false))
                  (Tree.witness (4) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (192 / 49) true)
                          (Tree.witness (-71 / 96) true))
                        (Tree.witness (4) true))
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-192 / 133) false)
                          (Tree.witness (-71 / 96) true))
                        (Tree.witness (64 / 43) false)))
                    (Tree.witness (-192 / 133) false))
                  (Tree.split
                    (Tree.witness (192 / 47) true)
                    (Tree.witness (-143 / 192) true))))
              (Tree.witness (3 / 2) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-16 / 11) false)
                  (Tree.split
                    (Tree.witness (64 / 43) false)
                    (Tree.witness (-96 / 67) false)))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (19 / 192) false)
                        (Tree.split
                          (Tree.witness (3 / 2) false)
                          (Tree.witness (19 / 192) false)))
                      (Tree.witness (3 / 32) false))
                    (Tree.witness (-192 / 133) false))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (96 / 25) true)
                      (Tree.split
                        (Tree.witness (-3 / 4) true)
                        (Tree.witness (96 / 65) false)))
                    (Tree.split
                      (Tree.witness (-71 / 96) true)
                      (Tree.split
                        (Tree.witness (-49 / 64) true)
                        (Tree.split
                          (Tree.witness (-192 / 133) false)
                          (Tree.witness (-73 / 96) true)))))))
              (Tree.split
                (Tree.witness (3 / 2) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (64 / 43) false)
                    (Tree.split
                      (Tree.witness (192 / 131) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-192 / 133) false)
                          (Tree.witness (5 / 48) false))
                        (Tree.witness (3 / 2) false))))
                  (Tree.witness (64 / 43) false))))))
        (Tree.witness (96 / 25) true)))
    (Tree.witness (32 / 21) false))

private theorem cover7LLRLRRRRLRRRLLLLRRR : Exterior false false false (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 4 cover7LLRLRRRRLRRRLLLLRRRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRLLLLRR : Exterior false false false (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (5 / 8), (3 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (5 / 8), (3 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 3 = (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (5 / 8), (3 / 4), (-1), (-7 / 8), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (5 / 8), (3 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 3 = (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (5 / 8), (3 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 3 (hl.symm ▸ cover7LLRLRRRRLRRRLLLLRRL) (hr.symm ▸ cover7LLRLRRRRLRRRLLLLRRR)


private theorem cover7LLRLRRRRLRRRLLLLR : Exterior false false false (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 2 = (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (1 / 2), (5 / 8), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 2 = (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (5 / 8), (3 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 2 (hl.symm ▸ cover7LLRLRRRRLRRRLLLLRL) (hr.symm ▸ cover7LLRLRRRRLRRRLLLLRR)


private theorem cover7LLRLRRRRLRRRLLLL : Exterior false false false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 1 = (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 1 = (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 1 (hl.symm ▸ cover7LLRLRRRRLRRRLLLLL) (hr.symm ▸ cover7LLRLRRRRLRRRLLLLR)

public theorem cover7LLRLRRRRLRRRLLLL_checked : Exterior false false false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := cover7LLRLRRRRLRRRLLLL

end CFM.Six.PhaseCover
