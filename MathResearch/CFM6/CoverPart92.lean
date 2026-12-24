module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover3RLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (31 / 192) false)
                  (Tree.witness (-139 / 192) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-139 / 192) true)))
          (Tree.witness (17 / 96) false))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (19 / 96) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (-137 / 192) true))
          (Tree.witness (31 / 192) false))
        (Tree.split
          (Tree.witness (-35 / 48) true)
          (Tree.witness (19 / 96) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (-45 / 64) true))))

private theorem cover3RLLLL : Exterior true false false (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true false false (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 0 cover3RLLLLTree (by decide +kernel)

private def cover3RLLLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-192 / 67) true)))
            (Tree.split
              (Tree.witness (-192 / 71) true)
              (Tree.split
                (Tree.witness (-49 / 64) true)
                (Tree.witness (-48 / 17) true)))))
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.witness (7 / 64) false)
            (Tree.witness (-151 / 192) true))))
      (Tree.witness (-16 / 5) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-192 / 67) true))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 65) true)
                    (Tree.witness (11 / 96) false))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-64 / 21) true)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-192 / 59) true)
              (Tree.split
                (Tree.witness (17 / 192) false)
                (Tree.witness (-1638027 / 6250000) true)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 61) true)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.witness (-64 / 21) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-24 / 7) true))))
          (Tree.split
            (Tree.witness (1 / 16) false)
            (Tree.split
              (Tree.witness (-16 / 5) true)
              (Tree.witness (1 / 24) false)))))))

private theorem cover3RLLLRLLL : Exterior true false false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true false false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 cover3RLLLRLLLTree (by decide +kernel)

private def cover3RLLLRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 67) true)
          (Tree.witness (-13 / 16) true))
        (Tree.witness (-25 / 32) true))
      (Tree.witness (-155 / 192) true))
    (Tree.witness (-192 / 59) true))

private theorem cover3RLLLRLLRL : Exterior true false false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1)⟩ : Box) :=
  check_sound true false false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 cover3RLLLRLLRLTree (by decide +kernel)

private def cover3RLLLRLLRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-149 / 192) true)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-77 / 96) true))
          (Tree.witness (-73 / 96) true))
        (Tree.witness (-77 / 96) true))
      (Tree.witness (-3) true))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-23 / 96) true)
            (Tree.split
              (Tree.witness (-96 / 31) true)
              (Tree.witness (-47 / 192) true)))
          (Tree.split
            (Tree.witness (11 / 96) false)
            (Tree.split
              (Tree.witness (-16 / 5) true)
              (Tree.witness (-15 / 64) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (-192 / 61) true)
              (Tree.witness (3 / 32) false)))
          (Tree.witness (23 / 192) false)))))

private theorem cover3RLLLRLLRRLLLL : Exterior true false false (⟨(0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 3 cover3RLLLRLLRRLLLLTree (by decide +kernel)

private def cover3RLLLRLLRRLLLRTree : Tree :=
  (Tree.split
    (Tree.witness (-79 / 96) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-155 / 192) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (-19 / 96) true)
                  (Tree.witness (15679283 / 100000000) false))))
            (Tree.witness (-13 / 16) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-79 / 96) true)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-53 / 64) true)))
        (Tree.witness (-13 / 16) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 59) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-15 / 64) true)
                  (Tree.split
                    (Tree.witness (-7 / 32) true)
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-161 / 192) true))))
                (Tree.witness (-47 / 192) true)))
            (Tree.split
              (Tree.witness (-83 / 96) true)
              (Tree.split
                (Tree.witness (-13 / 16) true)
                (Tree.witness (-7 / 32) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 19) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-7 / 32) true)
                  (Tree.witness (23 / 192) false))
                (Tree.witness (-32 / 9) true)))
            (Tree.split
              (Tree.witness (-167 / 192) true)
              (Tree.split
                (Tree.witness (-163 / 192) true)
                (Tree.witness (-192 / 49) true)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-55 / 64) true)
              (Tree.split
                (Tree.witness (23 / 192) false)
                (Tree.witness (-192 / 55) true)))
            (Tree.witness (-169 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-167 / 192) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-192 / 53) true)))
            (Tree.witness (-85 / 96) true))))))

private theorem cover3RLLLRLLRRLLLR : Exterior true false false (⟨(0), (1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(0), (1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 3 cover3RLLLRLLRRLLLRTree (by decide +kernel)


private theorem cover3RLLLRLLRRLLL : Exterior true false false (⟨(0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 2 = (⟨(0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 2 = (⟨(0), (1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover3RLLLRLLRRLLLL) (hr.symm ▸ cover3RLLLRLLRRLLLR)

private def cover3RLLLRLLRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-51 / 64) true)
        (Tree.witness (-96 / 29) true))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (17 / 192) false)
              (Tree.split
                (Tree.witness (-64 / 19) true)
                (Tree.witness (3 / 32) false)))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-155 / 192) true)
                (Tree.witness (7 / 96) false))))
          (Tree.witness (17 / 192) false))))
    (Tree.split
      (Tree.witness (-27 / 32) true)
      (Tree.split
        (Tree.witness (-155 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-27 / 32) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-27 / 32) true))
                      (Tree.witness (-53 / 64) true))
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-64 / 17) true)))
              (Tree.witness (-83 / 96) true))
            (Tree.witness (-53 / 64) true))
          (Tree.witness (-83 / 96) true)))))

private theorem cover3RLLLRLLRRLLR : Exterior true false false (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 2 cover3RLLLRLLRRLLRTree (by decide +kernel)


private theorem cover3RLLLRLLRRLL : Exterior true false false (⟨(0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 1 = (⟨(0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 1 = (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover3RLLLRLLRRLLL) (hr.symm ▸ cover3RLLLRLLRRLLR)

private def cover3RLLLRLLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-192 / 65) true))
        (Tree.witness (19 / 192) false))
      (Tree.witness (-161 / 192) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-27 / 32) true)
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (-55 / 64) true)))

private theorem cover3RLLLRLLRRLR : Exterior true false false (⟨(1 / 4), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(1 / 4), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 1 cover3RLLLRLLRRLRTree (by decide +kernel)


private theorem cover3RLLLRLLRRL : Exterior true false false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 0 = (⟨(0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover3RLLLRLLRRLL) (hr.symm ▸ cover3RLLLRLLRRLR)

private def cover3RLLLRLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-192 / 53) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-16 / 5) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 13) true)
              (Tree.split
                (Tree.witness (-24 / 7) true)
                (Tree.split
                  (Tree.witness (1 / 16) false)
                  (Tree.witness (-192 / 53) true))))
            (Tree.witness (-32 / 9) true)))
        (Tree.witness (-4) true)))
    (Tree.split
      (Tree.witness (-192 / 53) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-16 / 5) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-24 / 7) true)
                (Tree.witness (1 / 16) false))
              (Tree.witness (1 / 16) false))
            (Tree.witness (-192 / 55) true)))
        (Tree.witness (-96 / 23) true))))

private theorem cover3RLLLRLLRRR : Exterior true false false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) :=
  check_sound true false false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 0 cover3RLLLRLLRRRTree (by decide +kernel)


private theorem cover3RLLLRLLRR : Exterior true false false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover3RLLLRLLRRL) (hr.symm ▸ cover3RLLLRLLRRR)


private theorem cover3RLLLRLLR : Exterior true false false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover3RLLLRLLRL) (hr.symm ▸ cover3RLLLRLLRR)


private theorem cover3RLLLRLL : Exterior true false false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover3RLLLRLLL) (hr.symm ▸ cover3RLLLRLLR)

private def cover3RLLLRLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 17) true)
                (Tree.witness (-37 / 48) true))
              (Tree.witness (-37 / 48) true)))
          (Tree.witness (19 / 192) false))
        (Tree.witness (-25 / 32) true))
      (Tree.witness (-155 / 192) true))
    (Tree.witness (-51 / 64) true))

private theorem cover3RLLLRLRLLL : Exterior true false false (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 0 cover3RLLLRLRLLLTree (by decide +kernel)

private def cover3RLLLRLRLLRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 65) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-71 / 96) true)
              (Tree.split
                (Tree.witness (-192 / 61) true)
                (Tree.split
                  (Tree.witness (-3) true)
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.split
              (Tree.witness (-139 / 192) true)
              (Tree.witness (-96 / 29) true)))
          (Tree.witness (-96 / 31) true)))
      (Tree.split
        (Tree.witness (-192 / 65) true)
        (Tree.witness (-71 / 96) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-23 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-79 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-3 / 8) true)
                (Tree.split
                  (Tree.witness (-73 / 192) true)
                  (Tree.split
                    (Tree.witness (-71 / 192) true)
                    (Tree.witness (-192 / 59) true))))
              (Tree.witness (-85 / 192) true)))
          (Tree.witness (-96 / 29) true)))
      (Tree.split
        (Tree.witness (-96 / 31) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-73 / 192) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.split
                  (Tree.witness (-96 / 31) true)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-91 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 61) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-17 / 24) true)
                      (Tree.witness (1 / 16) false))
                    (Tree.witness (-145 / 192) true)))
                (Tree.witness (13 / 192) false))
              (Tree.split
                (Tree.witness (-41 / 96) true)
                (Tree.split
                  (Tree.witness (-5 / 12) true)
                  (Tree.split
                    (Tree.witness (-77 / 192) true)
                    (Tree.split
                      (Tree.witness (-23 / 32) true)
                      (Tree.split
                        (Tree.witness (-73 / 96) true)
                        (Tree.witness (-43 / 96) true))))))))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (-96 / 29) true))))))

private theorem cover3RLLLRLRLLRLLLL : Exterior true false false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (-1), (-3 / 4), (1 / 2), (1)⟩ : Box) :=
  check_sound true false false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (-1), (-3 / 4), (1 / 2), (1)⟩ : Box) 4 cover3RLLLRLRLLRLLLLTree (by decide +kernel)

private def cover3RLLLRLRLLRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-96 / 31) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (5 / 64) false)
              (Tree.split
                (Tree.witness (-96 / 29) true)
                (Tree.witness (7 / 96) false)))
            (Tree.witness (13 / 192) false))
          (Tree.split
            (Tree.witness (-16 / 5) true)
            (Tree.split
              (Tree.witness (7 / 96) false)
              (Tree.witness (-96 / 29) true)))))
      (Tree.split
        (Tree.witness (-192 / 61) true)
        (Tree.witness (13 / 192) false)))
    (Tree.split
      (Tree.split
        (Tree.witness (-17 / 48) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-71 / 192) true)
                (Tree.split
                  (Tree.witness (-3 / 8) true)
                  (Tree.split
                    (Tree.witness (-35 / 96) true)
                    (Tree.witness (-64 / 19) true))))
              (Tree.witness (-79 / 192) true))
            (Tree.witness (-17 / 48) true))
          (Tree.witness (-24 / 7) true)))
      (Tree.split
        (Tree.witness (-192 / 59) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 16) false)
              (Tree.split
                (Tree.witness (-19 / 48) true)
                (Tree.witness (11 / 192) false)))
            (Tree.witness (5 / 96) false))
          (Tree.witness (-192 / 55) true)))))

private theorem cover3RLLLRLRLLRLLLR : Exterior true false false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound true false false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (1 / 2), (1)⟩ : Box) 4 cover3RLLLRLRLLRLLLRTree (by decide +kernel)


private theorem cover3RLLLRLRLLRLLL : Exterior true false false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 3 = (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (-1), (-3 / 4), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 3 = (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 3 (hl.symm ▸ cover3RLLLRLRLLRLLLL) (hr.symm ▸ cover3RLLLRLRLLRLLLR)

private def cover3RLLLRLRLLRLLRTree : Tree :=
  (Tree.witness (-64 / 19) true)

private theorem cover3RLLLRLRLLRLLR : Exterior true false false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound true false false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 3 cover3RLLLRLRLLRLLRTree (by decide +kernel)


private theorem cover3RLLLRLRLLRLL : Exterior true false false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 2 = (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 2 = (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 2 (hl.symm ▸ cover3RLLLRLRLLRLLL) (hr.symm ▸ cover3RLLLRLRLLRLLR)

private def cover3RLLLRLRLLRLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-145 / 192) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-25 / 64) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-1 / 2) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-17 / 24) true)
                        (Tree.witness (-41 / 96) true))
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-23 / 64) true)
                          (Tree.witness (-143 / 192) true))
                        (Tree.witness (-77 / 192) true)))
                    (Tree.split
                      (Tree.witness (-67 / 96) true)
                      (Tree.split
                        (Tree.witness (-3 / 4) true)
                        (Tree.witness (-25 / 64) true))))
                  (Tree.witness (-35 / 48) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-47 / 64) true)
                      (Tree.split
                        (Tree.witness (-37 / 48) true)
                        (Tree.witness (-73 / 192) true)))
                    (Tree.witness (-73 / 96) true))
                  (Tree.witness (-25 / 32) true)))
              (Tree.split
                (Tree.witness (-77 / 192) true)
                (Tree.split
                  (Tree.witness (-41 / 96) true)
                  (Tree.split
                    (Tree.witness (-3 / 8) true)
                    (Tree.witness (-145 / 192) true))))))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-143 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-7 / 16) true)
                  (Tree.witness (-139 / 192) true))
                (Tree.witness (-137 / 192) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-25 / 32) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-17 / 24) true)
                      (Tree.split
                        (Tree.witness (-73 / 96) true)
                        (Tree.witness (-13 / 32) true)))
                    (Tree.witness (-145 / 192) true))
                  (Tree.witness (-37 / 48) true))
                (Tree.witness (-37 / 48) true))))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-149 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-37 / 96) true)
                  (Tree.witness (-49 / 64) true))
                (Tree.witness (-145 / 192) true))))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover3RLLLRLRLLRLRLL : Exterior true false false (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4), (-1), (-3 / 4), (1 / 2), (1)⟩ : Box) :=
  check_sound true false false (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4), (-1), (-3 / 4), (1 / 2), (1)⟩ : Box) 4 cover3RLLLRLRLLRLRLLTree (by decide +kernel)

private def cover3RLLLRLRLLRLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-77 / 96) true)
            (Tree.split
              (Tree.witness (-3 / 2) false)
              (Tree.witness (-51 / 64) true)))
          (Tree.witness (11 / 192) false))
        (Tree.witness (-19 / 24) true))
      (Tree.witness (-79 / 96) true))
    (Tree.witness (-157 / 192) true))

private theorem cover3RLLLRLRLLRLRLRL : Exterior true false false (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound true false false (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) 0 cover3RLLLRLRLLRLRLRLTree (by decide +kernel)

private def cover3RLLLRLRLLRLRLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-11 / 32) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-47 / 64) true)
                (Tree.witness (-73 / 192) true))
              (Tree.witness (-192 / 127) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-149 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-73 / 192) true)
                    (Tree.witness (-49 / 64) true))
                  (Tree.witness (-49 / 64) true)))
              (Tree.split
                (Tree.witness (-37 / 48) true)
                (Tree.split
                  (Tree.witness (-17 / 48) true)
                  (Tree.witness (7 / 96) false))))
            (Tree.witness (-145 / 192) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (7 / 96) false)
            (Tree.split
              (Tree.witness (-73 / 96) true)
              (Tree.witness (1 / 16) false)))
          (Tree.witness (-151 / 192) true)))
      (Tree.split
        (Tree.witness (-3 / 8) true)
        (Tree.split
          (Tree.witness (-25 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-143 / 192) true)
                (Tree.witness (-5 / 12) true))
              (Tree.witness (-23 / 64) true))
            (Tree.split
              (Tree.witness (-71 / 96) true)
              (Tree.split
                (Tree.witness (-151 / 192) true)
                (Tree.witness (-19 / 48) true)))))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-65 / 192) true)
          (Tree.split
            (Tree.witness (1 / 16) false)
            (Tree.witness (-32 / 21) false)))
        (Tree.witness (3 / 64) false))
      (Tree.split
        (Tree.witness (-3 / 8) true)
        (Tree.witness (13 / 192) false))))

private theorem cover3RLLLRLRLLRLRLRRLLL : Exterior true false false (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (-1), (-7 / 8), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) :=
  check_sound true false false (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (-1), (-7 / 8), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 3 cover3RLLLRLRLLRLRLRRLLLTree (by decide +kernel)

private def cover3RLLLRLRLLRLRLRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-96 / 65) false)
        (Tree.witness (-151 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-73 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-49 / 64) true)
                (Tree.witness (-27 / 64) true))
              (Tree.witness (-32 / 21) false))
            (Tree.witness (-145 / 192) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-73 / 192) true)
            (Tree.witness (-143 / 192) true))
          (Tree.witness (-25 / 32) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (-64 / 43) false)
        (Tree.split
          (Tree.witness (7 / 96) false)
          (Tree.witness (-79 / 96) true)))
      (Tree.split
        (Tree.witness (-192 / 125) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-3 / 8) true)
            (Tree.witness (-192 / 53) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-37 / 48) true)
              (Tree.witness (3 / 64) false))
            (Tree.witness (-155 / 192) true))))))

private theorem cover3RLLLRLRLLRLRLRRLLR : Exterior true false false (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (-7 / 8), (-3 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) :=
  check_sound true false false (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (-7 / 8), (-3 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 3 cover3RLLLRLRLLRLRLRRLLRTree (by decide +kernel)


private theorem cover3RLLLRLRLLRLRLRRLL : Exterior true false false (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 2 = (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (-1), (-7 / 8), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 2 = (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (-7 / 8), (-3 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 2 (hl.symm ▸ cover3RLLLRLRLLRLRLRRLLL) (hr.symm ▸ cover3RLLLRLRLLRLRLRRLLR)

private def cover3RLLLRLRLLRLRLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-19 / 24) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-3 / 4) true)
                  (Tree.witness (-73 / 192) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-71 / 192) true)
                      (Tree.witness (-151 / 192) true))
                    (Tree.witness (-151 / 192) true))
                  (Tree.witness (-3 / 8) true)))
              (Tree.split
                (Tree.witness (-143 / 192) true)
                (Tree.split
                  (Tree.witness (-151 / 192) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-19 / 48) true)
                      (Tree.witness (-25 / 32) true))
                    (Tree.witness (-25 / 32) true)))))
            (Tree.witness (-25 / 32) true))
          (Tree.witness (-25 / 32) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-19 / 24) true)
                (Tree.witness (3 / 64) false))
              (Tree.witness (-13 / 16) true))
            (Tree.witness (-5 / 6) true))
          (Tree.witness (-5 / 6) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-71 / 192) true)
                      (Tree.witness (-149 / 192) true))
                    (Tree.witness (-25 / 32) true))
                  (Tree.witness (-3 / 8) true))
                (Tree.witness (-11 / 32) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-25 / 32) true)
                  (Tree.split
                    (Tree.witness (-35 / 96) true)
                    (Tree.split
                      (Tree.witness (-37 / 96) true)
                      (Tree.witness (-155 / 192) true))))
                (Tree.split
                  (Tree.witness (-96 / 61) false)
                  (Tree.witness (-35 / 96) true))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-13 / 16) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-23 / 64) true)
                        (Tree.witness (-51 / 64) true))
                      (Tree.witness (-13 / 16) true))
                    (Tree.witness (-13 / 16) true)))
                (Tree.split
                  (Tree.witness (-13 / 16) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-23 / 64) true)
                      (Tree.witness (-13 / 16) true))
                    (Tree.witness (-13 / 16) true))))
              (Tree.witness (-155 / 192) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (11 / 192) false)
              (Tree.witness (-155 / 192) true))
            (Tree.witness (-5 / 6) true)))))
    (Tree.split
      (Tree.witness (-151 / 192) true)
      (Tree.split
        (Tree.witness (-53 / 64) true)
        (Tree.split
          (Tree.witness (-96 / 61) false)
          (Tree.witness (-53 / 64) true)))))

private theorem cover3RLLLRLRLLRLRLRRLR : Exterior true false false (⟨(0), (1 / 8), (-1 / 8), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) :=
  check_sound true false false (⟨(0), (1 / 8), (-1 / 8), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 2 cover3RLLLRLRLLRLRLRRLRTree (by decide +kernel)


private theorem cover3RLLLRLRLLRLRLRRL : Exterior true false false (⟨(0), (1 / 8), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 8), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 1 = (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 8), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 1 = (⟨(0), (1 / 8), (-1 / 8), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1 / 8), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 1 (hl.symm ▸ cover3RLLLRLRLLRLRLRRLL) (hr.symm ▸ cover3RLLLRLRLLRLRLRRLR)

private def cover3RLLLRLRLLRLRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-25 / 32) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-73 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-149 / 192) true)
                    (Tree.witness (-41 / 96) true))
                  (Tree.witness (5 / 96) false)))
              (Tree.witness (-73 / 96) true))
            (Tree.witness (7 / 192) false)))
        (Tree.witness (7 / 192) false))
      (Tree.split
        (Tree.witness (-37 / 48) true)
        (Tree.witness (11 / 192) false)))
    (Tree.witness (-157 / 192) true))

private theorem cover3RLLLRLRLLRLRLRRR : Exterior true false false (⟨(1 / 8), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) :=
  check_sound true false false (⟨(1 / 8), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 1 cover3RLLLRLRLLRLRLRRRTree (by decide +kernel)


private theorem cover3RLLLRLRLLRLRLRR : Exterior true false false (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 0 = (⟨(0), (1 / 8), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 0 = (⟨(1 / 8), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 0 (hl.symm ▸ cover3RLLLRLRLLRLRLRRL) (hr.symm ▸ cover3RLLLRLRLLRLRLRRR)


private theorem cover3RLLLRLRLLRLRLR : Exterior true false false (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (1 / 2), (1)⟩ : Box) 4 = (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (1 / 2), (1)⟩ : Box) 4 = (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (1 / 2), (1)⟩ : Box) 4 (hl.symm ▸ cover3RLLLRLRLLRLRLRL) (hr.symm ▸ cover3RLLLRLRLLRLRLRR)


private theorem cover3RLLLRLRLLRLRL : Exterior true false false (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 3 = (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4), (-1), (-3 / 4), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 3 = (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 3 (hl.symm ▸ cover3RLLLRLRLLRLRLL) (hr.symm ▸ cover3RLLLRLRLLRLRLR)

private def cover3RLLLRLRLLRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (-60607241 / 100000000) true)
    (Tree.split
      (Tree.witness (-157 / 192) true)
      (Tree.split
        (Tree.witness (-48 / 31) false)
        (Tree.witness (-13 / 16) true))))

private theorem cover3RLLLRLRLLRLRR : Exterior true false false (⟨(0), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound true false false (⟨(0), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 3 cover3RLLLRLRLLRLRRTree (by decide +kernel)


private theorem cover3RLLLRLRLLRLR : Exterior true false false (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 2 = (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 2 = (⟨(0), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 2 (hl.symm ▸ cover3RLLLRLRLLRLRL) (hr.symm ▸ cover3RLLLRLRLLRLRR)


private theorem cover3RLLLRLRLLRL : Exterior true false false (⟨(0), (1 / 4), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 1 = (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 1 = (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1 / 4), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 1 (hl.symm ▸ cover3RLLLRLRLLRLL) (hr.symm ▸ cover3RLLLRLRLLRLR)

private def cover3RLLLRLRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-32 / 11) true)
              (Tree.witness (-151 / 192) true))
            (Tree.witness (-3 / 4) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 31) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-71 / 96) true)
                    (Tree.witness (192) false))
                  (Tree.witness (1 / 16) false))
                (Tree.witness (-96 / 29) true)))
            (Tree.witness (-64) false)))
        (Tree.split
          (Tree.witness (5 / 96) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 59) true)
              (Tree.witness (11 / 192) false))
            (Tree.witness (1 / 24) false))))
      (Tree.witness (-96 / 29) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-37 / 48) true)
        (Tree.witness (1 / 32) false))
      (Tree.witness (-79 / 96) true)))

private theorem cover3RLLLRLRLLRR : Exterior true false false (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound true false false (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 1 cover3RLLLRLRLLRRTree (by decide +kernel)


private theorem cover3RLLLRLRLLR : Exterior true false false (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 0 = (⟨(0), (1 / 4), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 0 (hl.symm ▸ cover3RLLLRLRLLRL) (hr.symm ▸ cover3RLLLRLRLLRR)


private theorem cover3RLLLRLRLL : Exterior true false false (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover3RLLLRLRLLL) (hr.symm ▸ cover3RLLLRLRLLR)

private def cover3RLLLRLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (3 / 32) false)
      (Tree.split
        (Tree.witness (7 / 96) false)
        (Tree.split
          (Tree.witness (-161 / 192) true)
          (Tree.witness (13 / 192) false))))
    (Tree.witness (7 / 96) false))

private theorem cover3RLLLRLRLRL : Exterior true false false (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 0 cover3RLLLRLRLRLTree (by decide +kernel)

private def cover3RLLLRLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (13 / 192) false)
          (Tree.split
            (Tree.witness (-65 / 192) true)
            (Tree.witness (11 / 192) false)))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 19) true)
              (Tree.split
                (Tree.witness (5 / 64) false)
                (Tree.witness (-96 / 65) false)))
            (Tree.witness (17 / 192) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 19) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-24 / 7) true)
                  (Tree.witness (-1 / 3) true))
                (Tree.witness (-192 / 125) false)))
            (Tree.split
              (Tree.witness (-24 / 7) true)
              (Tree.split
                (Tree.witness (1 / 16) false)
                (Tree.witness (-32 / 9) true)))))
        (Tree.split
          (Tree.witness (5 / 96) false)
          (Tree.split
            (Tree.witness (-1 / 3) true)
            (Tree.witness (7 / 192) false)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (3 / 64) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (5 / 96) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (11 / 192) false)
                    (Tree.split
                      (Tree.witness (-67 / 192) true)
                      (Tree.witness (3 / 64) false)))
                  (Tree.witness (-59 / 192) true)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (1 / 24) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-11 / 32) true)
                        (Tree.split
                          (Tree.witness (5 / 96) false)
                          (Tree.split
                            (Tree.split
                              (Tree.witness (-5 / 6) true)
                              (Tree.split
                                (Tree.witness (-192 / 121) false)
                                (Tree.witness (-161 / 192) true)))
                            (Tree.witness (7 / 192) false))))
                      (Tree.witness (1 / 32) false)))
                  (Tree.witness (1 / 48) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-79 / 96) true)
                    (Tree.split
                      (Tree.witness (-192 / 121) false)
                      (Tree.witness (-157 / 192) true)))
                  (Tree.witness (1 / 32) false))))
            (Tree.witness (5 / 192) false)))
        (Tree.witness (1 / 48) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 125) false)
            (Tree.witness (-167 / 192) true))
          (Tree.split
            (Tree.witness (-8 / 5) false)
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 24) false)
                (Tree.witness (-83 / 96) true))
              (Tree.witness (-85 / 96) true))))
        (Tree.witness (7 / 192) false))))

private theorem cover3RLLLRLRLRRL : Exterior true false false (⟨(0), (1 / 4), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) :=
  check_sound true false false (⟨(0), (1 / 4), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 1 cover3RLLLRLRLRRLTree (by decide +kernel)

private def cover3RLLLRLRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (1 / 32) false)
      (Tree.split
        (Tree.split
          (Tree.witness (3 / 64) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 19) true)
              (Tree.witness (3 / 64) false))
            (Tree.witness (7 / 192) false)))
        (Tree.witness (1 / 48) false)))
    (Tree.witness (1 / 32) false))

private theorem cover3RLLLRLRLRRR : Exterior true false false (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) :=
  check_sound true false false (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 1 cover3RLLLRLRLRRRTree (by decide +kernel)


private theorem cover3RLLLRLRLRR : Exterior true false false (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 0 = (⟨(0), (1 / 4), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 0 (hl.symm ▸ cover3RLLLRLRLRRL) (hr.symm ▸ cover3RLLLRLRLRRR)


private theorem cover3RLLLRLRLR : Exterior true false false (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover3RLLLRLRLRL) (hr.symm ▸ cover3RLLLRLRLRR)


private theorem cover3RLLLRLRL : Exterior true false false (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover3RLLLRLRLL) (hr.symm ▸ cover3RLLLRLRLR)

private def cover3RLLLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-79 / 96) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 29) true)
            (Tree.witness (-157 / 192) true))
          (Tree.witness (-157 / 192) true))
        (Tree.witness (-155 / 192) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-5 / 6) true)
              (Tree.witness (19 / 192) false))
            (Tree.witness (-163 / 192) true))
          (Tree.witness (-163 / 192) true))
        (Tree.witness (-27 / 32) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 31) false)
                (Tree.witness (-192 / 55) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (17 / 192) false)
                      (Tree.witness (-192 / 125) false))
                    (Tree.witness (-64 / 41) false))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (3 / 64) false)
                      (Tree.split
                        (Tree.witness (-169 / 192) true)
                        (Tree.witness (1 / 24) false)))
                    (Tree.witness (1 / 16) false)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-48 / 13) true)
                    (Tree.witness (-192 / 119) false))
                  (Tree.split
                    (Tree.witness (-96 / 25) true)
                    (Tree.split
                      (Tree.witness (1 / 24) false)
                      (Tree.witness (-96 / 59) false))))))
            (Tree.witness (-8 / 5) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-27 / 32) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-48 / 31) false)
                  (Tree.witness (-29 / 32) true))
                (Tree.split
                  (Tree.witness (-96 / 61) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (5 / 192) false)
                      (Tree.witness (-89 / 96) true))
                    (Tree.witness (-15 / 16) true)))))
            (Tree.witness (-175 / 192) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-85 / 96) true)
                (Tree.witness (-192 / 55) true))
              (Tree.split
                (Tree.witness (3 / 64) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-96 / 25) true)
                    (Tree.witness (3 / 64) false))
                  (Tree.witness (7 / 192) false))))
            (Tree.witness (-59 / 64) true))
          (Tree.witness (-11 / 12) true)))))

private theorem cover3RLLLRLRR : Exterior true false false (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true false false (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) 3 cover3RLLLRLRRTree (by decide +kernel)


private theorem cover3RLLLRLR : Exterior true false false (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover3RLLLRLRL) (hr.symm ▸ cover3RLLLRLRR)


private theorem cover3RLLLRL : Exterior true false false (⟨(0), (1 / 2), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1 / 2), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover3RLLLRLL) (hr.symm ▸ cover3RLLLRLR)

private def cover3RLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-32 / 11) true)
        (Tree.split
          (Tree.witness (1 / 12) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 16) false)
                (Tree.witness (-96 / 29) true))
              (Tree.split
                (Tree.witness (1 / 32) false)
                (Tree.split
                  (Tree.witness (-96 / 31) true)
                  (Tree.witness (1 / 48) false))))
            (Tree.split
              (Tree.witness (-16 / 5) true)
              (Tree.witness (11 / 192) false)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-53 / 64) true)
          (Tree.witness (-96 / 31) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-163 / 192) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-167 / 192) true))
              (Tree.witness (-5 / 6) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-163 / 192) true)
                  (Tree.witness (1 / 12) false))
                (Tree.witness (-7 / 8) true))
              (Tree.witness (-53 / 64) true)))
          (Tree.witness (-64 / 17) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-157 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 61) true)
                  (Tree.witness (5 / 192) false))
                (Tree.witness (-192 / 61) true))
              (Tree.witness (-157 / 192) true))
            (Tree.split
              (Tree.witness (-64 / 21) true)
              (Tree.witness (-77 / 96) true))))
        (Tree.witness (11 / 192) false))
      (Tree.split
        (Tree.witness (-161 / 192) true)
        (Tree.split
          (Tree.witness (-167 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-173 / 192) true)
                  (Tree.witness (5 / 192) false))
                (Tree.witness (-61 / 64) true))
              (Tree.witness (-61 / 64) true))
            (Tree.witness (-11 / 12) true))))))

private theorem cover3RLLLRR : Exterior true false false (⟨(1 / 2), (1), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true false false (⟨(1 / 2), (1), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 cover3RLLLRRTree (by decide +kernel)


private theorem cover3RLLLR : Exterior true false false (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(0), (1 / 2), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(1 / 2), (1), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover3RLLLRL) (hr.symm ▸ cover3RLLLRR)


private theorem cover3RLLL : Exterior true false false (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover3RLLLL) (hr.symm ▸ cover3RLLLR)

public theorem cover3RLLL_checked : Exterior true false false (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) := cover3RLLL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRLLLTree : Tree :=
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
                (Tree.witness (15679283 / 100000000) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (-17 / 64) true)
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) true)
                      (Tree.witness (-60607241 / 100000000) true))))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (15679283 / 100000000) false)))))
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
                            (Tree.witness (-60607241 / 100000000) true)
                            (Tree.witness (-1638027 / 6250000) true))
                          (Tree.split
                            (Tree.witness (15679283 / 100000000) false)
                            (Tree.witness (-1638027 / 6250000) true)))
                        (Tree.witness (-60607241 / 100000000) true)))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-60607241 / 100000000) true))
                      (Tree.witness (-60607241 / 100000000) true))))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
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
                        (Tree.witness (-60607241 / 100000000) true))
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (15679283 / 100000000) false))))))
          (Tree.split
            (Tree.witness (5 / 32) false)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-60607241 / 100000000) true)))))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (15679283 / 100000000) false)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRLLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRLLRTree : Tree :=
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
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-60607241 / 100000000) true)
                          (Tree.split
                            (Tree.witness (15679283 / 100000000) false)
                            (Tree.witness (-17 / 64) true)))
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
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (15679283 / 100000000) false))))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true)))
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

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRLLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) 1 = (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) 1 = (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRLR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) 0 = (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) 0 = (⟨(-21 / 128), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLLLTree : Tree :=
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
                  (Tree.witness (-17 / 64) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-17 / 64) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-1638027 / 6250000) true))))))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (15679283 / 100000000) false)))))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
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
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-50000000 / 18699419) true))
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
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-60607241 / 100000000) true)))
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-192 / 71) true)))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-192 / 71) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-50000000 / 18699419) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-13 / 48) true))))))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (67 / 128), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (67 / 128), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 2 = (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 2 = (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (67 / 128), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-17 / 64) true)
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
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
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
                  (Tree.witness (-39 / 64) true)
                  (Tree.witness (-1638027 / 6250000) true)))))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))))))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-17 / 64) true)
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
                  (Tree.witness (-60607241 / 100000000) true)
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
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLRLLLLL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-49 / 128), (-97 / 256), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-49 / 128), (-97 / 256), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLRLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (5 / 32) false)
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.witness (15679283 / 100000000) false))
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
                    (Tree.witness (-60607241 / 100000000) true)))))
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-39 / 64) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.witness (-17 / 64) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (25000000 / 5300587) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-17 / 64) true)
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-13 / 48) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-17 / 64) true)
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLRLLLLR : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-97 / 256), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-97 / 256), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLRLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLRLLLL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-43 / 256), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) 1 = (⟨(-11 / 64), (-43 / 256), (-49 / 128), (-97 / 256), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-43 / 256), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) 1 = (⟨(-11 / 64), (-43 / 256), (-97 / 256), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-43 / 256), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLRLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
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
              (Tree.witness (-13 / 48) true)
              (Tree.witness (-60607241 / 100000000) true)))))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLRLLLR : Exterior false true false (⟨(-43 / 256), (-21 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-43 / 256), (-21 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLRLLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) 0 = (⟨(-11 / 64), (-43 / 256), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) 0 = (⟨(-43 / 256), (-21 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLRLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLRLLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLRLLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (35 / 128), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (35 / 128), (9 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLRLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (9 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (9 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (9 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLRLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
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
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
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
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-17 / 64) true))
                (Tree.witness (15679283 / 100000000) false))))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLRLRLLL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-49 / 128), (-97 / 256), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-49 / 128), (-97 / 256), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLRLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLRLRLLRLTree : Tree :=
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
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true))))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-39 / 64) true)))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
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
                (Tree.witness (-1638027 / 6250000) true)))))))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLRLRLLRL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLRLRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLRLRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-17 / 64) true)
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
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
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
            (Tree.witness (-60607241 / 100000000) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-60607241 / 100000000) true)))
                  (Tree.witness (-39 / 64) true))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (29 / 192) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (29 / 192) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-39 / 64) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLRLRLLRR : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLRLRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLRLRLLR : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-97 / 256), (-3 / 8), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-43 / 256), (-97 / 256), (-3 / 8), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 2 = (⟨(-11 / 64), (-43 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-43 / 256), (-97 / 256), (-3 / 8), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 2 = (⟨(-11 / 64), (-43 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-43 / 256), (-97 / 256), (-3 / 8), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLRLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLRLRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLRLRLL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-43 / 256), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 1 = (⟨(-11 / 64), (-43 / 256), (-49 / 128), (-97 / 256), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-43 / 256), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 1 = (⟨(-11 / 64), (-43 / 256), (-97 / 256), (-3 / 8), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-43 / 256), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLRLRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLRLRLRTree : Tree :=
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
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (-39 / 64) true)
                  (Tree.witness (15679283 / 100000000) false))))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLRLRLR : Exterior false true false (⟨(-43 / 256), (-21 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-43 / 256), (-21 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLRLRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 0 = (⟨(-11 / 64), (-43 / 256), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 0 = (⟨(-43 / 256), (-21 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLRLRRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLRLRR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (35 / 128), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (35 / 128), (9 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLRLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 3 = (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 3 = (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLRRLTree : Tree :=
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
                (Tree.witness (-17 / 64) true)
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
          (Tree.witness (-13 / 48) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-1638027 / 6250000) true)))))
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
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLRRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (37 / 64), (75 / 128), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (37 / 64), (75 / 128), (17 / 64), (9 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-60607241 / 100000000) true)))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-39 / 64) true)
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-60607241 / 100000000) true))))))
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-39 / 64) true)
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
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-1638027 / 6250000) true)))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-39 / 64) true))
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-39 / 64) true)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLRRRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.witness (-13 / 48) true)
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
                  (Tree.witness (-17 / 64) true)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (-1638027 / 6250000) true)))))
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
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
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (-1638027 / 6250000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLRRRR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (35 / 128), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (35 / 128), (9 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLRRR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLRR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 3 = (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (37 / 64), (75 / 128), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 3 = (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 2 = (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 2 = (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 1 = (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 1 = (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (15679283 / 100000000) false))))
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
              (Tree.witness (-17 / 64) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-39 / 64) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRRL : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-25 / 64), (-49 / 128), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-25 / 64), (-49 / 128), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRRRTree : Tree :=
  (Tree.split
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
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.split
          (Tree.witness (-13 / 48) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-13 / 48) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true)))))))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.witness (-13 / 48) true)
          (Tree.witness (29 / 192) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-13 / 48) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-13 / 48) true)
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
              (Tree.witness (-13 / 48) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRRR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-49 / 128), (-3 / 8), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-49 / 128), (-3 / 8), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-21 / 128), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 1 = (⟨(-21 / 128), (-5 / 32), (-25 / 64), (-49 / 128), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-21 / 128), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 1 = (⟨(-21 / 128), (-5 / 32), (-49 / 128), (-3 / 8), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-21 / 128), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 0 = (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 0 = (⟨(-21 / 128), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRRR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRR_checked : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRR

end CFM.Six.PhaseCover
