module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover1RLLRLTree : Tree :=
  (Tree.witness (-60607241 / 100000000) true)

private theorem cover1RLLRL : Exterior true true false (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true true false (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 cover1RLLRLTree (by decide +kernel)

private def cover1RLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 25) true)
              (Tree.witness (-55 / 96) true))
            (Tree.witness (-37 / 64) true))
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.witness (-113 / 192) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-17 / 32) true)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (-97 / 192) true)))
              (Tree.witness (-25 / 48) true))
            (Tree.witness (-35 / 64) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-25 / 48) true)
                (Tree.witness (-192 / 71) true))
              (Tree.split
                (Tree.witness (-53 / 96) true)
                (Tree.witness (-96 / 35) true)))
            (Tree.witness (-103 / 192) true))))
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.witness (-64 / 21) true)
          (Tree.witness (-192 / 67) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (-29 / 48) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-55 / 96) true)
              (Tree.witness (97 / 192) false))
            (Tree.witness (-115 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-37 / 64) true)
              (Tree.split
                (Tree.witness (17 / 32) false)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.split
        (Tree.witness (-67 / 96) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 21) true)
            (Tree.split
              (Tree.witness (-3) true)
              (Tree.witness (-133 / 192) true)))
          (Tree.witness (-64 / 19) true)))))

private theorem cover1RLLRRLL : Exterior true true false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true true false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 cover1RLLRRLLTree (by decide +kernel)

private def cover1RLLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-113 / 192) true)
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-37 / 64) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 67) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-60607241 / 100000000) true)
                          (Tree.split
                            (Tree.witness (-60607241 / 100000000) true)
                            (Tree.split
                              (Tree.split
                                (Tree.witness (-192 / 65) true)
                                (Tree.witness (-60607241 / 100000000) true))
                              (Tree.witness (-60607241 / 100000000) true))))
                        (Tree.witness (-60607241 / 100000000) true)))
                    (Tree.split
                      (Tree.witness (-192 / 67) true)
                      (Tree.witness (-60607241 / 100000000) true)))
                  (Tree.witness (-7 / 16) true)))
              (Tree.witness (-37 / 64) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-45 / 64) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-64 / 21) true)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-48) false))))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover1RLLRRLR : Exterior true true false (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true true false (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 cover1RLLRRLRTree (by decide +kernel)


private theorem cover1RLLRRL : Exterior true true false (⟨(0), (1 / 2), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(0), (1 / 2), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover1RLLRRLL) (hr.symm ▸ cover1RLLRRLR)

private def cover1RLLRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.witness (-115 / 192) true)))
        (Tree.witness (-50000000 / 18699419) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.witness (-23 / 48) true))
              (Tree.witness (-50000000 / 18699419) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.witness (-49 / 96) true))
              (Tree.witness (-50000000 / 18699419) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-101 / 192) true)
              (Tree.witness (-32) false))
            (Tree.split
              (Tree.witness (-9 / 16) true)
              (Tree.witness (-48 / 17) true))))
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 192) false)
              (Tree.witness (-50000000 / 18699419) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.witness (-33 / 64) true))
              (Tree.witness (-50000000 / 18699419) true))))))
    (Tree.witness (-192 / 71) true))

private theorem cover1RLLRRRLL : Exterior true true false (⟨(1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true true false (⟨(1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 3 cover1RLLRRRLLTree (by decide +kernel)

private def cover1RLLRRRLRLLTree : Tree :=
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
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-50000000 / 18699419) true)))
          (Tree.witness (-50000000 / 18699419) true)))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover1RLLRRRLRLL : Exterior true true false (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true true false (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 cover1RLLRRRLRLLTree (by decide +kernel)

private def cover1RLLRRRLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-35 / 64) true)
          (Tree.witness (-35 / 64) true))
        (Tree.witness (-96 / 35) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (53 / 96) false)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 71) true)
                    (Tree.witness (33 / 64) false))
                  (Tree.witness (-50000000 / 18699419) true))
                (Tree.witness (101 / 192) false))
              (Tree.split
                (Tree.witness (-29 / 48) true)
                (Tree.split
                  (Tree.witness (103 / 192) false)
                  (Tree.witness (-60607241 / 100000000) true)))))
          (Tree.split
            (Tree.witness (95 / 192) false)
            (Tree.split
              (Tree.witness (1 / 2) false)
              (Tree.split
                (Tree.witness (-55 / 96) true)
                (Tree.witness (31 / 64) false)))))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (-3) true)))))
    (Tree.witness (-113 / 192) true))

private theorem cover1RLLRRRLRLRL : Exterior true true false (⟨(1 / 2), (3 / 4), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound true true false (⟨(1 / 2), (3 / 4), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 1 cover1RLLRRRLRLRLTree (by decide +kernel)

private def cover1RLLRRRLRLRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-192 / 65) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (32 / 29) true))
            (Tree.split
              (Tree.witness (-48 / 17) true)
              (Tree.split
                (Tree.witness (192 / 169) true)
                (Tree.witness (-2 / 3) true))))
          (Tree.split
            (Tree.witness (-64 / 23) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (96 / 85) true)
                (Tree.witness (-50000000 / 18699419) true)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (33 / 64) false)
                (Tree.witness (-192 / 71) true))
              (Tree.witness (31 / 64) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-53 / 96) true)
                    (Tree.witness (-32 / 11) true))
                  (Tree.split
                    (Tree.witness (-53 / 96) true)
                    (Tree.split
                      (Tree.witness (49 / 96) false)
                      (Tree.witness (-9 / 16) true))))
                (Tree.witness (-48 / 17) true))
              (Tree.witness (101 / 192) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 23) true)
              (Tree.witness (33 / 64) false))
            (Tree.split
              (Tree.witness (-3) true)
              (Tree.witness (64 / 61) true)))))
      (Tree.witness (-48 / 17) true)))

private theorem cover1RLLRRRLRLRRL : Exterior true true false (⟨(3 / 4), (1), (-1), (-3 / 4), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound true true false (⟨(3 / 4), (1), (-1), (-3 / 4), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 2 cover1RLLRRRLRLRRLTree (by decide +kernel)

private def cover1RLLRRRLRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-35 / 64) true)
      (Tree.witness (-96 / 35) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (192 / 173) true)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 17) true)
              (Tree.split
                (Tree.witness (32 / 29) true)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-7 / 12) true)
              (Tree.split
                (Tree.witness (192 / 179) true)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-109 / 192) true)
                    (Tree.witness (-32 / 11) true))
                  (Tree.witness (-17 / 32) true))
                (Tree.witness (-113 / 192) true))
              (Tree.split
                (Tree.witness (191 / 192) true)
                (Tree.split
                  (Tree.witness (-192 / 65) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (1) true)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-3) true)))))
            (Tree.split
              (Tree.witness (-29 / 48) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.split
                      (Tree.witness (16 / 15) true)
                      (Tree.witness (-60607241 / 100000000) true)))
                  (Tree.split
                    (Tree.witness (-115 / 192) true)
                    (Tree.split
                      (Tree.witness (191 / 192) true)
                      (Tree.witness (-60607241 / 100000000) true))))
                (Tree.witness (-60607241 / 100000000) true))))))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover1RLLRRRLRLRRR : Exterior true true false (⟨(3 / 4), (1), (-3 / 4), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound true true false (⟨(3 / 4), (1), (-3 / 4), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 2 cover1RLLRRRLRLRRRTree (by decide +kernel)


private theorem cover1RLLRRRLRLRR : Exterior true true false (⟨(3 / 4), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(3 / 4), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 1 = (⟨(3 / 4), (1), (-1), (-3 / 4), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(3 / 4), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 1 = (⟨(3 / 4), (1), (-3 / 4), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(3 / 4), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 1 (hl.symm ▸ cover1RLLRRRLRLRRL) (hr.symm ▸ cover1RLLRRRLRLRRR)


private theorem cover1RLLRRRLRLR : Exterior true true false (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 0 = (⟨(1 / 2), (3 / 4), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 0 = (⟨(3 / 4), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 0 (hl.symm ▸ cover1RLLRRRLRLRL) (hr.symm ▸ cover1RLLRRRLRLRR)


private theorem cover1RLLRRRLRL : Exterior true true false (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover1RLLRRRLRLL) (hr.symm ▸ cover1RLLRRRLRLR)

private def cover1RLLRRRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (-143 / 192) true)
    (Tree.witness (-96 / 31) true))

private theorem cover1RLLRRRLRR : Exterior true true false (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) :=
  check_sound true true false (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) 4 cover1RLLRRRLRRTree (by decide +kernel)


private theorem cover1RLLRRRLR : Exterior true true false (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover1RLLRRRLRL) (hr.symm ▸ cover1RLLRRRLRR)


private theorem cover1RLLRRRL : Exterior true true false (⟨(1 / 2), (1), (-1), (-1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (-1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (-1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(1 / 2), (1), (-1), (-1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover1RLLRRRLL) (hr.symm ▸ cover1RLLRRRLR)

private def cover1RLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-109 / 192) true)
        (Tree.split
          (Tree.witness (-55 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 192) false)
              (Tree.witness (-55 / 96) true))
            (Tree.witness (-7 / 12) true))))
      (Tree.split
        (Tree.witness (-47 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-32) false)
              (Tree.witness (-65 / 96) true))
            (Tree.witness (-137 / 192) true))
          (Tree.split
            (Tree.witness (-64 / 23) true)
            (Tree.split
              (Tree.witness (0) false)
              (Tree.witness (-60607241 / 100000000) true))))))
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.witness (-47 / 64) true)))

private theorem cover1RLLRRRR : Exterior true true false (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true true false (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 cover1RLLRRRRTree (by decide +kernel)


private theorem cover1RLLRRR : Exterior true true false (⟨(1 / 2), (1), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(1 / 2), (1), (-1), (-1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(1 / 2), (1), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover1RLLRRRL) (hr.symm ▸ cover1RLLRRRR)


private theorem cover1RLLRR : Exterior true true false (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(0), (1 / 2), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(1 / 2), (1), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover1RLLRRL) (hr.symm ▸ cover1RLLRRR)


private theorem cover1RLLR : Exterior true true false (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover1RLLRL) (hr.symm ▸ cover1RLLRR)

public theorem cover1RLLR_checked : Exterior true true false (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) := cover1RLLR
private def cover5LLRRRRRLRLLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-49 / 192) true)
        (Tree.split
          (Tree.witness (96 / 55) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (-47 / 192) true))
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.witness (192 / 109) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (192 / 113) false))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-25 / 96) true)
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.witness (25000000 / 5300587) true)))
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.witness (-1638027 / 6250000) true)))))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.witness (-49 / 192) true)))
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 19) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 115) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (192 / 115) false)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (25000000 / 5300587) true)
                            (Tree.split
                              (Tree.witness (25000000 / 5300587) true)
                              (Tree.split
                                (Tree.split
                                  (Tree.witness (-50000000 / 38852541) false)
                                  (Tree.split
                                    (Tree.witness (-49 / 192) true)
                                    (Tree.witness (25000000 / 5300587) true)))
                                (Tree.witness (25000000 / 5300587) true))))
                          (Tree.witness (25000000 / 5300587) true)))
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-1 / 4) true)
                          (Tree.witness (48 / 29) false))
                        (Tree.split
                          (Tree.witness (-47 / 192) true)
                          (Tree.split
                            (Tree.witness (25000000 / 5300587) true)
                            (Tree.split
                              (Tree.witness (25000000 / 5300587) true)
                              (Tree.split
                                (Tree.witness (-64 / 49) false)
                                (Tree.witness (-49 / 192) true))))))
                      (Tree.witness (-1638027 / 6250000) true))))
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (192 / 41) true))))))

private theorem cover5LLRRRRRLRLLLRLR : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 0 cover5LLRRRRRLRLLLRLRTree (by decide +kernel)

public theorem cover5LLRRRRRLRLLLRLR_checked : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := cover5LLRRRRRLRLLLRLR
private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (64 / 13) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 13) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (64 / 13) true))
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.split
                        (Tree.witness (64 / 13) true)
                        (Tree.witness (15679283 / 100000000) false)))))
                (Tree.witness (64 / 13) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true)))))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) 0 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRLRLLLTree : Tree :=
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
                  (Tree.witness (64 / 13) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRLRLLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (15 / 32), (31 / 64), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (15 / 32), (31 / 64), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 3 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRLRLLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRLRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (-113 / 192) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 13) true)
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (25000000 / 5300587) true)))
    (Tree.witness (25000000 / 5300587) true))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRLRLLRL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (1 / 2), (33 / 64), (7 / 32), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (1 / 2), (33 / 64), (7 / 32), (1 / 4)⟩ : Box) 4 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRLRLLRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRLRLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 13) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (64 / 13) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (64 / 13) true))))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (24 / 5) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (64 / 13) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (24 / 5) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (24 / 5) true)
                  (Tree.witness (-50000000 / 18699419) true))
                (Tree.witness (24 / 5) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (24 / 5) true)
                    (Tree.split
                      (Tree.witness (-29 / 48) true)
                      (Tree.witness (24 / 5) true)))
                  (Tree.witness (-115 / 192) true))
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-60607241 / 100000000) true)))))))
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
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (64 / 13) true))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (64 / 13) true)
                    (Tree.split
                      (Tree.witness (-29 / 48) true)
                      (Tree.witness (25000000 / 5300587) true))))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (24 / 5) true)
                  (Tree.witness (-115 / 192) true))
                (Tree.witness (25000000 / 5300587) true)))))
        (Tree.witness (-115 / 192) true))
      (Tree.split
        (Tree.witness (64 / 13) true)
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRLRLLRRL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (33 / 64), (17 / 32), (7 / 32), (15 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (33 / 64), (17 / 32), (7 / 32), (15 / 64)⟩ : Box) 0 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRLRLLRRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRLRLLRRRTree : Tree :=
  (Tree.split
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
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-192 / 73) true)))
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
                  (Tree.witness (-29 / 48) true))
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (24 / 5) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-115 / 192) true)
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-50000000 / 18699419) true)
                          (Tree.witness (-60607241 / 100000000) true))
                        (Tree.witness (-60607241 / 100000000) true))
                      (Tree.witness (-1638027 / 6250000) true))))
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
                            (Tree.witness (-60607241 / 100000000) true))
                          (Tree.witness (25000000 / 5300587) true))
                        (Tree.witness (-60607241 / 100000000) true))
                      (Tree.witness (-1638027 / 6250000) true)))
                  (Tree.split
                    (Tree.witness (-115 / 192) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.split
                        (Tree.witness (-17 / 64) true)
                        (Tree.witness (-29 / 48) true)))))
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRLRLLRRR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (33 / 64), (17 / 32), (15 / 64), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (33 / 64), (17 / 32), (15 / 64), (1 / 4)⟩ : Box) 0 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRLRLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRLRLLRR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (33 / 64), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (33 / 64), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (33 / 64), (17 / 32), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (33 / 64), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (33 / 64), (17 / 32), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (33 / 64), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRLRLLRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRLRLLRRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRLRLLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 3 = (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (1 / 2), (33 / 64), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 3 = (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (33 / 64), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRLRLLRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRLRLLRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRLRLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 2 = (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (15 / 32), (31 / 64), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 2 = (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRLRLLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRLRLLR)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRLRLRTree : Tree :=
  (Tree.witness (25000000 / 5300587) true)

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRLRLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 2 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRLRL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 1 = (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 1 = (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRLRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRLRLR)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.witness (25000000 / 5300587) true)))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRLRRLL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (15 / 32), (31 / 64), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (15 / 32), (31 / 64), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 3 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRLRRLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRLRRLRLTree : Tree :=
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
          (Tree.witness (24 / 5) true)
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRLRRLRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (1 / 2), (33 / 64), (7 / 32), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (1 / 2), (33 / 64), (7 / 32), (1 / 4)⟩ : Box) 4 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRLRRLRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRLRRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (-115 / 192) true)
    (Tree.split
      (Tree.split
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
                        (Tree.split
                          (Tree.witness (24 / 5) true)
                          (Tree.witness (15679283 / 100000000) false))
                        (Tree.witness (25000000 / 5300587) true))))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (24 / 5) true)
                    (Tree.split
                      (Tree.witness (-115 / 192) true)
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-1638027 / 6250000) true))))
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-29 / 48) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-115 / 192) true)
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
                    (Tree.witness (-29 / 48) true)))))))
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
              (Tree.witness (-29 / 48) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true)))))
          (Tree.split
            (Tree.witness (-19 / 32) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-29 / 48) true))
                (Tree.witness (-60607241 / 100000000) true)))))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRLRRLRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (33 / 64), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (33 / 64), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 4 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRLRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRLRRLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (1 / 2), (33 / 64), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (33 / 64), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRLRRLRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRLRRLRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRLRRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 2 = (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (15 / 32), (31 / 64), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 2 = (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRLRRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRLRRLR)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRLRRRTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRLRRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 2 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRLRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 1 = (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 1 = (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRLRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRLRRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRLR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 0 = (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 0 = (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRLRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRLRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (3 / 16), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (3 / 16), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (3 / 16), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (3 / 16), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRLR)

public theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRL_checked : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (3 / 16), (1 / 4)⟩ : Box) := cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRRLLTree : Tree :=
  (Tree.split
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
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
      (Tree.split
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
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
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
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.witness (25000000 / 5300587) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRRLL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (131 / 256), (525 / 1024), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (131 / 256), (525 / 1024), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRRLRLTree : Tree :=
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
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (25000000 / 5300587) true)))
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true))))))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (-60607241 / 100000000) true)))))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRRLRL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (131 / 512), (33 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRRLRRLTree : Tree :=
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
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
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
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRRLRRL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRRLRRRLLLTree : Tree :=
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
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))))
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
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (25000000 / 5300587) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (5 / 32) false)))))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRRLRRRLLL : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-197 / 512), (-787 / 2048), (525 / 1024), (1051 / 2048), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-365 / 2048), (-197 / 512), (-787 / 2048), (525 / 1024), (1051 / 2048), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRRLRRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRRLRRRLLRTree : Tree :=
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
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.witness (-1638027 / 6250000) true))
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
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-60607241 / 100000000) true)))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (25000000 / 5300587) true)))))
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
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRRLRRRLLR : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-365 / 2048), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRRLRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRRLRRRLL : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-197 / 512), (-787 / 2048), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-365 / 2048), (-197 / 512), (-787 / 2048), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) 2 = (⟨(-183 / 1024), (-365 / 2048), (-197 / 512), (-787 / 2048), (525 / 1024), (1051 / 2048), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-365 / 2048), (-197 / 512), (-787 / 2048), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) 2 = (⟨(-183 / 1024), (-365 / 2048), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-365 / 2048), (-197 / 512), (-787 / 2048), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRRLRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRRLRRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRRLRRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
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
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.witness (25000000 / 5300587) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRRLRRRLR : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-787 / 2048), (-393 / 1024), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-365 / 2048), (-787 / 2048), (-393 / 1024), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRRLRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRRLRRRL : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-365 / 2048), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) 1 = (⟨(-183 / 1024), (-365 / 2048), (-197 / 512), (-787 / 2048), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-365 / 2048), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) 1 = (⟨(-183 / 1024), (-365 / 2048), (-787 / 2048), (-393 / 1024), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-365 / 2048), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRRLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRRLRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRRLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-60607241 / 100000000) true)))))))
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRRLRRRR : Exterior false true false (⟨(-365 / 2048), (-91 / 512), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-365 / 2048), (-91 / 512), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRRLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRRLRRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) 0 = (⟨(-183 / 1024), (-365 / 2048), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) 0 = (⟨(-365 / 2048), (-91 / 512), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRRLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRRLRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 4 = (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 4 = (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRRLR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 3 = (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 3 = (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRRL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 2 = (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (131 / 256), (525 / 1024), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 2 = (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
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
            (Tree.witness (25000000 / 5300587) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 1 = (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 1 = (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRRR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRR_checked : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRRR
private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLLTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (1 / 2), (33 / 64), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (1 / 2), (33 / 64), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (32 / 7) true)
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-17 / 64) true)
                            (Tree.witness (25000000 / 5300587) true))
                          (Tree.split
                            (Tree.split
                              (Tree.witness (-1638027 / 6250000) true)
                              (Tree.split
                                (Tree.split
                                  (Tree.split
                                    (Tree.witness (-17 / 64) true)
                                    (Tree.split
                                      (Tree.witness (-1638027 / 6250000) true)
                                      (Tree.witness (32 / 7) true)))
                                  (Tree.witness (-1638027 / 6250000) true))
                                (Tree.split
                                  (Tree.split
                                    (Tree.witness (-17 / 64) true)
                                    (Tree.split
                                      (Tree.witness (-1638027 / 6250000) true)
                                      (Tree.split
                                        (Tree.witness (-1638027 / 6250000) true)
                                        (Tree.split
                                          (Tree.witness (32 / 7) true)
                                          (Tree.split
                                            (Tree.witness (-59 / 96) true)
                                            (Tree.witness (-1638027 / 6250000) true))))))
                                  (Tree.witness (-1638027 / 6250000) true))))
                            (Tree.witness (192 / 41) true)))
                        (Tree.witness (-1638027 / 6250000) true))))
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true))))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (9 / 32), (5 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (32 / 7) true))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.witness (-64 / 49) false)))))
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRLTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRLTree : Tree :=
  (Tree.split
    (Tree.witness (192 / 41) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (192 / 41) true)))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (33 / 64), (67 / 128), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (33 / 64), (67 / 128), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRLLLTree : Tree :=
  (Tree.split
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
              (Tree.witness (32 / 7) true)))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-48 / 37) false)))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-48 / 37) false))))
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.witness (32 / 7) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRLLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRLLRLLTree : Tree :=
  (Tree.witness (-17 / 64) true)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRLLRLL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (67 / 128), (135 / 256), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (67 / 128), (135 / 256), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-48 / 37) false))
                  (Tree.witness (192 / 41) true)))
              (Tree.witness (-1638027 / 6250000) true)))))
      (Tree.split
        (Tree.witness (-17 / 64) true)
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.split
                      (Tree.witness (32 / 7) true)
                      (Tree.split
                        (Tree.witness (-119 / 192) true)
                        (Tree.witness (-17 / 64) true))))
                  (Tree.witness (192 / 41) true)))
              (Tree.witness (-17 / 64) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (32 / 7) true)
                      (Tree.witness (-17 / 64) true))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-48 / 37) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.split
                        (Tree.witness (-48 / 37) false)
                        (Tree.witness (-1638027 / 6250000) true))))
                  (Tree.witness (32 / 7) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (32 / 7) true)
                          (Tree.split
                            (Tree.witness (-17 / 64) true)
                            (Tree.witness (-119 / 192) true)))
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-1638027 / 6250000) true)
                            (Tree.witness (32 / 7) true))
                          (Tree.split
                            (Tree.witness (-1638027 / 6250000) true)
                            (Tree.witness (-59 / 96) true)))
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-119 / 192) true)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.split
                        (Tree.witness (-59 / 96) true)
                        (Tree.witness (-1638027 / 6250000) true))))
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.split
                      (Tree.witness (-59 / 96) true)
                      (Tree.split
                        (Tree.witness (-119 / 192) true)
                        (Tree.witness (32 / 7) true))))))
              (Tree.witness (-1638027 / 6250000) true))))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRLLRLRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (39 / 64), (157 / 256), (9 / 32), (37 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (39 / 64), (157 / 256), (9 / 32), (37 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRLLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRLLRLRRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.split
        (Tree.witness (32 / 7) true)
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-48 / 37) false))
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.witness (-48 / 37) false))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRLLRLRRLL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (157 / 256), (79 / 128), (9 / 32), (73 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (157 / 256), (79 / 128), (9 / 32), (73 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRLLRLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRLLRLRRLRLTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRLLRLRRLRL : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-47 / 128), (-187 / 512), (135 / 256), (17 / 32), (157 / 256), (79 / 128), (9 / 32), (73 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-89 / 512), (-11 / 64), (-47 / 128), (-187 / 512), (135 / 256), (17 / 32), (157 / 256), (79 / 128), (9 / 32), (73 / 256)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRLLRLRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRLLRLRRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (192 / 41) true))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (32 / 7) true)))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.witness (29 / 192) false))))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRLLRLRRLRRL : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-187 / 512), (-93 / 256), (135 / 256), (271 / 512), (157 / 256), (79 / 128), (9 / 32), (73 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-89 / 512), (-11 / 64), (-187 / 512), (-93 / 256), (135 / 256), (271 / 512), (157 / 256), (79 / 128), (9 / 32), (73 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRLLRLRRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRLLRLRRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-48 / 37) false))
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.witness (-64 / 49) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-17 / 64) true)
                  (Tree.witness (29 / 192) false))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (29 / 192) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-48 / 37) false)
                  (Tree.witness (-119 / 192) true))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (29 / 192) false)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.split
                (Tree.witness (29 / 192) false)
                (Tree.witness (-17 / 64) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-119 / 192) true)
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.witness (-59 / 96) true)))
              (Tree.split
                (Tree.witness (-119 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (32 / 7) true))
                  (Tree.split
                    (Tree.witness (-17 / 64) true)
                    (Tree.witness (-119 / 192) true))))))))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-48 / 37) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 49) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-48 / 37) false)))
        (Tree.split
          (Tree.witness (29 / 192) false)
          (Tree.split
            (Tree.witness (29 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-59 / 96) true)
                (Tree.split
                  (Tree.witness (-64 / 49) false)
                  (Tree.witness (29 / 192) false)))
              (Tree.witness (29 / 192) false)))))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRLLRLRRLRRR : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-187 / 512), (-93 / 256), (271 / 512), (17 / 32), (157 / 256), (79 / 128), (9 / 32), (73 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-89 / 512), (-11 / 64), (-187 / 512), (-93 / 256), (271 / 512), (17 / 32), (157 / 256), (79 / 128), (9 / 32), (73 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRLLRLRRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRLLRLRRLRR : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-187 / 512), (-93 / 256), (135 / 256), (17 / 32), (157 / 256), (79 / 128), (9 / 32), (73 / 256)⟩ : Box) := by
  have hl : left (⟨(-89 / 512), (-11 / 64), (-187 / 512), (-93 / 256), (135 / 256), (17 / 32), (157 / 256), (79 / 128), (9 / 32), (73 / 256)⟩ : Box) 2 = (⟨(-89 / 512), (-11 / 64), (-187 / 512), (-93 / 256), (135 / 256), (271 / 512), (157 / 256), (79 / 128), (9 / 32), (73 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-89 / 512), (-11 / 64), (-187 / 512), (-93 / 256), (135 / 256), (17 / 32), (157 / 256), (79 / 128), (9 / 32), (73 / 256)⟩ : Box) 2 = (⟨(-89 / 512), (-11 / 64), (-187 / 512), (-93 / 256), (271 / 512), (17 / 32), (157 / 256), (79 / 128), (9 / 32), (73 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-89 / 512), (-11 / 64), (-187 / 512), (-93 / 256), (135 / 256), (17 / 32), (157 / 256), (79 / 128), (9 / 32), (73 / 256)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRLLRLRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRLLRLRRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRLLRLRRLR : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (157 / 256), (79 / 128), (9 / 32), (73 / 256)⟩ : Box) := by
  have hl : left (⟨(-89 / 512), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (157 / 256), (79 / 128), (9 / 32), (73 / 256)⟩ : Box) 1 = (⟨(-89 / 512), (-11 / 64), (-47 / 128), (-187 / 512), (135 / 256), (17 / 32), (157 / 256), (79 / 128), (9 / 32), (73 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-89 / 512), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (157 / 256), (79 / 128), (9 / 32), (73 / 256)⟩ : Box) 1 = (⟨(-89 / 512), (-11 / 64), (-187 / 512), (-93 / 256), (135 / 256), (17 / 32), (157 / 256), (79 / 128), (9 / 32), (73 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-89 / 512), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (157 / 256), (79 / 128), (9 / 32), (73 / 256)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRLLRLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRLLRLRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRLLRLRRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (157 / 256), (79 / 128), (9 / 32), (73 / 256)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (157 / 256), (79 / 128), (9 / 32), (73 / 256)⟩ : Box) 0 = (⟨(-45 / 256), (-89 / 512), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (157 / 256), (79 / 128), (9 / 32), (73 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (157 / 256), (79 / 128), (9 / 32), (73 / 256)⟩ : Box) 0 = (⟨(-89 / 512), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (157 / 256), (79 / 128), (9 / 32), (73 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (157 / 256), (79 / 128), (9 / 32), (73 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRLLRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRLLRLRRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRLLRLRRRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRLLRLRRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (157 / 256), (79 / 128), (73 / 256), (37 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (157 / 256), (79 / 128), (73 / 256), (37 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRLLRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRLLRLRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (157 / 256), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (157 / 256), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 4 = (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (157 / 256), (79 / 128), (9 / 32), (73 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (157 / 256), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 4 = (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (157 / 256), (79 / 128), (73 / 256), (37 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (157 / 256), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRLLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRLLRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRLLRLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 3 = (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (39 / 64), (157 / 256), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 3 = (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (157 / 256), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRLLRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 2 = (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (67 / 128), (135 / 256), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 2 = (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRLLRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRLLRRTree : Tree :=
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
                  (Tree.witness (-64 / 49) false)
                  (Tree.witness (32 / 7) true))))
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
                        (Tree.witness (-59 / 96) true))
                      (Tree.witness (-59 / 96) true)))
                  (Tree.witness (192 / 41) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (32 / 7) true)
                        (Tree.witness (-48 / 37) false))
                      (Tree.witness (32 / 7) true))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (29 / 192) false)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-119 / 192) true)
                            (Tree.witness (32 / 7) true))
                          (Tree.witness (29 / 192) false)))
                      (Tree.witness (32 / 7) true)))
                  (Tree.witness (32 / 7) true))))
            (Tree.witness (192 / 41) true)))
        (Tree.witness (32 / 7) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRLLRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-93 / 256), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-93 / 256), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRLLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 1 = (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 1 = (⟨(-45 / 256), (-11 / 64), (-93 / 256), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRLL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 0 = (⟨(-23 / 128), (-45 / 256), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 0 = (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (37 / 128), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (37 / 128), (19 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (9 / 32), (19 / 64)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (9 / 32), (19 / 64)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (37 / 128), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (9 / 32), (19 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRRLLTree : Tree :=
  (Tree.split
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
                (Tree.witness (-48 / 37) false))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 41) true)
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 49) false)
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.witness (-48 / 37) false))
              (Tree.witness (192 / 41) true)))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-48 / 37) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-48 / 37) false))
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.witness (-48 / 37) false))))
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRRLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRRLRLTree : Tree :=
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
                  (Tree.witness (-48 / 37) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-48 / 37) false)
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
                (Tree.split
                  (Tree.witness (29 / 192) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (29 / 192) false)))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-64 / 49) false)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRRLRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (67 / 128), (17 / 32), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (67 / 128), (17 / 32), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRRLRRLTree : Tree :=
  (Tree.split
    (Tree.witness (32 / 7) true)
    (Tree.split
      (Tree.witness (29 / 192) false)
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRRLRRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-93 / 256), (-23 / 64), (67 / 128), (135 / 256), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-93 / 256), (-23 / 64), (67 / 128), (135 / 256), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.witness (29 / 192) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.witness (32 / 7) true))
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (32 / 7) true))))))
        (Tree.witness (32 / 7) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (32 / 7) true))
            (Tree.witness (29 / 192) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (29 / 192) false)
                    (Tree.witness (-48 / 37) false))
                  (Tree.split
                    (Tree.witness (29 / 192) false)
                    (Tree.witness (-48 / 37) false)))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (32 / 7) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (29 / 192) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (-17 / 64) true)))
                  (Tree.witness (32 / 7) true))))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (29 / 192) false)
                    (Tree.split
                      (Tree.witness (32 / 7) true)
                      (Tree.witness (29 / 192) false))))
                (Tree.witness (29 / 192) false)))))
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.witness (29 / 192) false)
              (Tree.witness (32 / 7) true))))))
    (Tree.split
      (Tree.witness (32 / 7) true)
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.witness (192 / 41) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRRLRRRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-93 / 256), (-23 / 64), (135 / 256), (17 / 32), (79 / 128), (159 / 256), (9 / 32), (37 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-93 / 256), (-23 / 64), (135 / 256), (17 / 32), (79 / 128), (159 / 256), (9 / 32), (37 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRRLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRRLRRRRTree : Tree :=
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
              (Tree.witness (29 / 192) false)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (29 / 192) false)))
            (Tree.witness (29 / 192) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.witness (29 / 192) false)
              (Tree.witness (32 / 7) true))
            (Tree.witness (-64 / 49) false))))
      (Tree.witness (29 / 192) false))
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.witness (29 / 192) false)
              (Tree.witness (-1638027 / 6250000) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRRLRRRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-93 / 256), (-23 / 64), (135 / 256), (17 / 32), (159 / 256), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-93 / 256), (-23 / 64), (135 / 256), (17 / 32), (159 / 256), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRRLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRRLRRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-93 / 256), (-23 / 64), (135 / 256), (17 / 32), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-93 / 256), (-23 / 64), (135 / 256), (17 / 32), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) 3 = (⟨(-45 / 256), (-11 / 64), (-93 / 256), (-23 / 64), (135 / 256), (17 / 32), (79 / 128), (159 / 256), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-93 / 256), (-23 / 64), (135 / 256), (17 / 32), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) 3 = (⟨(-45 / 256), (-11 / 64), (-93 / 256), (-23 / 64), (135 / 256), (17 / 32), (159 / 256), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-93 / 256), (-23 / 64), (135 / 256), (17 / 32), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRRLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRRLRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-93 / 256), (-23 / 64), (67 / 128), (17 / 32), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-93 / 256), (-23 / 64), (67 / 128), (17 / 32), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) 2 = (⟨(-45 / 256), (-11 / 64), (-93 / 256), (-23 / 64), (67 / 128), (135 / 256), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-93 / 256), (-23 / 64), (67 / 128), (17 / 32), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) 2 = (⟨(-45 / 256), (-11 / 64), (-93 / 256), (-23 / 64), (135 / 256), (17 / 32), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-93 / 256), (-23 / 64), (67 / 128), (17 / 32), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRRLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) 1 = (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (67 / 128), (17 / 32), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) 1 = (⟨(-45 / 256), (-11 / 64), (-93 / 256), (-23 / 64), (67 / 128), (17 / 32), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) 0 = (⟨(-23 / 128), (-45 / 256), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) 0 = (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRRRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (79 / 128), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (79 / 128), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (79 / 128), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (79 / 128), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 3 = (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 3 = (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (79 / 128), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 2 = (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (33 / 64), (67 / 128), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 2 = (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 1 = (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 1 = (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 0 = (⟨(-3 / 16), (-23 / 128), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 0 = (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 4 = (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 4 = (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 3 = (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 3 = (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 2 = (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (1 / 2), (33 / 64), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 2 = (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLRTree : Tree :=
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
                    (Tree.witness (192 / 41) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.split
                          (Tree.witness (192 / 41) true)
                          (Tree.split
                            (Tree.split
                              (Tree.witness (32 / 7) true)
                              (Tree.split
                                (Tree.witness (29 / 192) false)
                                (Tree.witness (192 / 41) true)))
                            (Tree.witness (192 / 41) true))))
                      (Tree.witness (25000000 / 5300587) true)))
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 1 = (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 1 = (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRLR)

public theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRL_checked : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRRL
private def cover7LLRLRRRRLRRRLLLRLRRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.split
        (Tree.witness (19 / 192) false)
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover7LLRLRRRRLRRRLLLRLRRLLL : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) 2 cover7LLRLRRRRLRRRLLLRLRRLLLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRLLLRLRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (19 / 192) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (96 / 65) false))
        (Tree.witness (3 / 32) false)))
    (Tree.witness (3 / 32) false))

private theorem cover7LLRLRRRRLRRRLLLRLRRLLRL : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (5 / 8), (11 / 16), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (5 / 8), (11 / 16), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) 3 cover7LLRLRRRRLRRRLLLRLRRLLRLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRLLLRLRRLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (5 / 48) false)
      (Tree.split
        (Tree.witness (5 / 48) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-143 / 192) true)
            (Tree.split
              (Tree.witness (-192 / 133) false)
              (Tree.witness (-47 / 64) true)))
          (Tree.witness (19 / 192) false))))
    (Tree.witness (17 / 192) false))

private theorem cover7LLRLRRRRLRRRLLLRLRRLLRRLL : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-7 / 8), (-13 / 16), (1 / 2), (9 / 16)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-7 / 8), (-13 / 16), (1 / 2), (9 / 16)⟩ : Box) 0 cover7LLRLRRRRLRRRLLLRLRRLLRRLLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRLLLRLRRLLRRLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-7 / 24) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (3 / 2) false)
            (Tree.witness (5 / 48) false))
          (Tree.witness (32 / 21) false))
        (Tree.split
          (Tree.witness (5 / 48) false)
          (Tree.witness (-29 / 96) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-96 / 67) false)
                      (Tree.witness (5 / 48) false))
                    (Tree.witness (-29 / 96) true))
                  (Tree.witness (-55 / 192) true))
                (Tree.witness (-96 / 67) false))
              (Tree.split
                (Tree.witness (3 / 2) false)
                (Tree.witness (-192 / 133) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (5 / 48) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-47 / 64) true)
                    (Tree.split
                      (Tree.witness (-16 / 11) false)
                      (Tree.witness (-139 / 192) true)))
                  (Tree.witness (19 / 192) false)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-71 / 96) true)
                    (Tree.witness (64 / 17) true))
                  (Tree.witness (19 / 192) false))
                (Tree.witness (-47 / 64) true))))
          (Tree.split
            (Tree.witness (3 / 2) false)
            (Tree.split
              (Tree.witness (-29 / 96) true)
              (Tree.witness (3 / 2) false))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-19 / 64) true)
                (Tree.witness (-96 / 67) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 65) false)
                  (Tree.witness (19 / 192) false))
                (Tree.witness (-192 / 133) false)))
            (Tree.witness (3 / 32) false))
          (Tree.split
            (Tree.witness (-7 / 24) true)
            (Tree.split
              (Tree.witness (-5 / 16) true)
              (Tree.split
                (Tree.witness (-19 / 64) true)
                (Tree.split
                  (Tree.witness (96 / 65) false)
                  (Tree.witness (-7 / 24) true)))))))))

private theorem cover7LLRLRRRRLRRRLLLRLRRLLRRLRL : Exterior false false false (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-7 / 8), (-13 / 16), (9 / 16), (5 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-7 / 8), (-13 / 16), (9 / 16), (5 / 8)⟩ : Box) 1 cover7LLRLRRRRLRRRLLLRLRRLLRRLRLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRLLLRLRRLLRRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (5 / 48) false)
    (Tree.split
      (Tree.witness (5 / 48) false)
      (Tree.split
        (Tree.split
          (Tree.witness (19 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-59 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (19 / 192) false)
                    (Tree.witness (-5 / 16) true))
                  (Tree.witness (-29 / 96) true)))
              (Tree.split
                (Tree.witness (64 / 43) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-71 / 96) true)
                    (Tree.witness (3 / 2) false))
                  (Tree.split
                    (Tree.witness (-71 / 96) true)
                    (Tree.witness (64 / 43) false)))))
            (Tree.witness (3 / 32) false)))
        (Tree.witness (3 / 32) false))))

private theorem cover7LLRLRRRRLRRRLLLRLRRLLRRLRR : Exterior false false false (⟨(-3 / 32), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-7 / 8), (-13 / 16), (9 / 16), (5 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-3 / 32), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-7 / 8), (-13 / 16), (9 / 16), (5 / 8)⟩ : Box) 1 cover7LLRLRRRRLRRRLLLRLRRLLRRLRRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRLLLRLRRLLRRLR : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-7 / 8), (-13 / 16), (9 / 16), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-7 / 8), (-13 / 16), (9 / 16), (5 / 8)⟩ : Box) 0 = (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-7 / 8), (-13 / 16), (9 / 16), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-7 / 8), (-13 / 16), (9 / 16), (5 / 8)⟩ : Box) 0 = (⟨(-3 / 32), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-7 / 8), (-13 / 16), (9 / 16), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-7 / 8), (-13 / 16), (9 / 16), (5 / 8)⟩ : Box) 0 (hl.symm ▸ cover7LLRLRRRRLRRRLLLRLRRLLRRLRL) (hr.symm ▸ cover7LLRLRRRRLRRRLLLRLRRLLRRLRR)


private theorem cover7LLRLRRRRLRRRLLLRLRRLLRRL : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-7 / 8), (-13 / 16), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-7 / 8), (-13 / 16), (1 / 2), (5 / 8)⟩ : Box) 4 = (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-7 / 8), (-13 / 16), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-7 / 8), (-13 / 16), (1 / 2), (5 / 8)⟩ : Box) 4 = (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-7 / 8), (-13 / 16), (9 / 16), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-7 / 8), (-13 / 16), (1 / 2), (5 / 8)⟩ : Box) 4 (hl.symm ▸ cover7LLRLRRRRLRRRLLLRLRRLLRRLL) (hr.symm ▸ cover7LLRLRRRRLRRRLLLRLRRLLRRLR)

private def cover7LLRLRRRRLRRRLLLRLRRLLRRRTree : Tree :=
  (Tree.split
    (Tree.witness (17 / 192) false)
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-55 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (3 / 32) false)
              (Tree.witness (-29 / 96) true))
            (Tree.witness (-55 / 192) true))))
      (Tree.witness (1 / 12) false)))

private theorem cover7LLRLRRRRLRRRLLLRLRRLLRRR : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-13 / 16), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-13 / 16), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) 4 cover7LLRLRRRRLRRRLLLRLRRLLRRRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRLLLRLRRLLRR : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) 3 = (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-7 / 8), (-13 / 16), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) 3 = (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-13 / 16), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) 3 (hl.symm ▸ cover7LLRLRRRRLRRRLLLRLRRLLRRL) (hr.symm ▸ cover7LLRLRRRRLRRRLLLRLRRLLRRR)


private theorem cover7LLRLRRRRLRRRLLLRLRRLLR : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) 2 = (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (5 / 8), (11 / 16), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) 2 = (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) 2 (hl.symm ▸ cover7LLRLRRRRLRRRLLLRLRRLLRL) (hr.symm ▸ cover7LLRLRRRRLRRRLLLRLRRLLRR)


private theorem cover7LLRLRRRRLRRRLLLRLRRLL : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) 1 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) 1 = (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) 1 (hl.symm ▸ cover7LLRLRRRRLRRRLLLRLRRLLL) (hr.symm ▸ cover7LLRLRRRRLRRRLLLRLRRLLR)

private def cover7LLRLRRRRLRRRLLLRLRRLRTree : Tree :=
  (Tree.witness (1 / 12) false)

private theorem cover7LLRLRRRRLRRRLLLRLRRLR : Exterior false false false (⟨(-1 / 16), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 16), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) 1 cover7LLRLRRRRLRRRLLLRLRRLRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRLLLRLRRL : Exterior false false false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) 0 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) 0 = (⟨(-1 / 16), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) 0 (hl.symm ▸ cover7LLRLRRRRLRRRLLLRLRRLL) (hr.symm ▸ cover7LLRLRRRRLRRRLLLRLRRLR)

private def cover7LLRLRRRRLRRRLLLRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.witness (-31 / 96) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-5 / 16) true)
              (Tree.split
                (Tree.witness (-1 / 3) true)
                (Tree.split
                  (Tree.witness (-5 / 16) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-59 / 192) true)
                        (Tree.split
                          (Tree.witness (-31 / 96) true)
                          (Tree.witness (96 / 65) false)))
                      (Tree.witness (-21 / 64) true))
                    (Tree.witness (-59 / 192) true)))))
            (Tree.witness (-67 / 192) true))
          (Tree.witness (-61 / 192) true))))
    (Tree.split
      (Tree.witness (-11 / 32) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (3 / 32) false)
            (Tree.witness (-11 / 32) true))
          (Tree.witness (-5 / 16) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-21 / 64) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (17 / 192) false)
                      (Tree.witness (-21 / 64) true))
                    (Tree.witness (-59 / 192) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (3 / 32) false)
                      (Tree.witness (-31 / 96) true))
                    (Tree.witness (3 / 32) false))))
              (Tree.witness (5 / 64) false))
            (Tree.witness (-65 / 192) true))
          (Tree.split
            (Tree.witness (5 / 64) false)
            (Tree.witness (-65 / 192) true))))))

private theorem cover7LLRLRRRRLRRRLLLRLRRR : Exterior false false false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 0 cover7LLRLRRRRLRRRLLLRLRRRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRLLLRLRR : Exterior false false false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 4 = (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 4 = (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 4 (hl.symm ▸ cover7LLRLRRRRLRRRLLLRLRRL) (hr.symm ▸ cover7LLRLRRRRLRRRLLLRLRRR)

public theorem cover7LLRLRRRRLRRRLLLRLRR_checked : Exterior false false false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := cover7LLRLRRRRLRRRLLLRLRR

end CFM.Six.PhaseCover
