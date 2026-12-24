module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover2RRLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-95 / 192) true)
        (Tree.split
          (Tree.witness (-101 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 163) false)
              (Tree.witness (-95 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-49 / 96) true)
                  (Tree.split
                    (Tree.witness (-17 / 32) true)
                    (Tree.witness (192 / 173) false)))
                (Tree.witness (-37 / 64) true))
              (Tree.witness (-33 / 64) true)))))
      (Tree.witness (-109 / 192) true))
    (Tree.witness (-101 / 192) true))

private theorem cover2RRLRRLLL : Exterior true false true (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 3 cover2RRLRRLLLTree (by decide +kernel)

private def cover2RRLRRLLRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-17 / 32) true)
    (Tree.split
      (Tree.witness (-49 / 96) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 24) true)
                (Tree.witness (-96 / 47) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (31 / 32) false)
                  (Tree.split
                    (Tree.witness (-192 / 91) false)
                    (Tree.witness (-55 / 96) true)))
                (Tree.witness (-48 / 23) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (-55 / 96) true)
                (Tree.witness (-32 / 15) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-53 / 96) true)
                        (Tree.witness (47 / 48) false))
                      (Tree.split
                        (Tree.witness (-109 / 192) true)
                        (Tree.split
                          (Tree.witness (-13 / 24) true)
                          (Tree.witness (-192 / 91) false))))
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.split
                    (Tree.witness (-64 / 29) false)
                    (Tree.witness (-115 / 192) true)))
                (Tree.witness (-64 / 29) false))))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 83) false)
            (Tree.split
              (Tree.witness (-103 / 192) true)
              (Tree.split
                (Tree.witness (-101 / 192) true)
                (Tree.witness (-96 / 43) false))))
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover2RRLRRLLRLLL : Exterior true false true (⟨(0), (1 / 4), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 4), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 cover2RRLRRLLRLLLTree (by decide +kernel)

private def cover2RRLRRLLRLLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-9 / 16) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-19 / 32) true)
          (Tree.split
            (Tree.witness (-29 / 48) true)
            (Tree.split
              (Tree.witness (-115 / 192) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-9 / 16) true)))))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-109 / 192) true)))

private theorem cover2RRLRRLLRLLRL : Exterior true false true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 cover2RRLRRLLRLLRLTree (by decide +kernel)

private def cover2RRLRRLLRLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-55 / 96) true)
          (Tree.split
            (Tree.witness (-17 / 32) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-53 / 96) true)
                  (Tree.split
                    (Tree.witness (-55 / 96) true)
                    (Tree.witness (192 / 181) false)))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-103 / 192) true))))
        (Tree.split
          (Tree.witness (-107 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 29) false)
              (Tree.witness (-1 / 2) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-9 / 16) true)
                    (Tree.split
                      (Tree.witness (192 / 175) false)
                      (Tree.split
                        (Tree.witness (-1) true)
                        (Tree.split
                          (Tree.witness (-1) true)
                          (Tree.witness (-113 / 192) true)))))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-53 / 96) true)
                      (Tree.split
                        (Tree.witness (-1) true)
                        (Tree.witness (-103 / 192) true)))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1) true)
                        (Tree.split
                          (Tree.witness (-1) true)
                          (Tree.witness (-109 / 192) true)))
                      (Tree.witness (-1) true))))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-107 / 192) true)
                    (Tree.split
                      (Tree.witness (-101 / 192) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-1) true)
                          (Tree.witness (-37 / 64) true))
                        (Tree.witness (-33 / 64) true))))
                  (Tree.split
                    (Tree.witness (-103 / 192) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-1) true)
                          (Tree.witness (-9 / 16) true))
                        (Tree.witness (-97 / 192) true))
                      (Tree.witness (-96 / 95) true))))
                (Tree.witness (-113 / 192) true))))))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.witness (-49 / 96) true))

private theorem cover2RRLRRLLRLLRRL : Exterior true false true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 cover2RRLRRLLRLLRRLTree (by decide +kernel)

private def cover2RRLRRLLRLLRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-37 / 64) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 23) false)
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.split
          (Tree.witness (-48 / 23) false)
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-109 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 59) false)
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.witness (-1) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-37 / 64) true)
                (Tree.witness (-1) true))
              (Tree.witness (-1) true)))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-53 / 96) true)
              (Tree.split
                (Tree.witness (-33 / 64) true)
                (Tree.witness (-192 / 89) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (-9 / 16) true)
                (Tree.witness (-64 / 29) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (-113 / 192) true))
                  (Tree.witness (-97 / 192) true))
                (Tree.witness (-1) true))))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.witness (-5 / 6) true)
        (Tree.split
          (Tree.witness (-32 / 15) false)
          (Tree.witness (-113 / 192) true)))))

private theorem cover2RRLRRLLRLLRRRLLL : Exterior true false true (⟨(1 / 4), (3 / 8), (1 / 4), (1 / 2), (-1 / 4), (0), (0), (1 / 4), (0), (1 / 4)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (3 / 8), (1 / 4), (1 / 2), (-1 / 4), (0), (0), (1 / 4), (0), (1 / 4)⟩ : Box) 1 cover2RRLRRLLRLLRRRLLLTree (by decide +kernel)

private def cover2RRLRRLLRLLRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-29 / 48) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1) true)))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-109 / 192) true)
            (Tree.split
              (Tree.witness (-7 / 12) true)
              (Tree.split
                (Tree.witness (-109 / 192) true)
                (Tree.witness (-1) true))))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.witness (-55 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 89) false)
            (Tree.witness (-1) true))
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 24) true)
                (Tree.witness (-1) true))
              (Tree.witness (-1) true))
            (Tree.witness (-1) true))
          (Tree.witness (-29 / 48) true)))
      (Tree.split
        (Tree.witness (-1) true)
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1) true))
            (Tree.witness (-1) true))))))

private theorem cover2RRLRRLLRLLRRRLLR : Exterior true false true (⟨(3 / 8), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0), (0), (1 / 4), (0), (1 / 4)⟩ : Box) :=
  check_sound true false true (⟨(3 / 8), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0), (0), (1 / 4), (0), (1 / 4)⟩ : Box) 1 cover2RRLRRLLRLLRRRLLRTree (by decide +kernel)


private theorem cover2RRLRRLLRLLRRRLL : Exterior true false true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0), (0), (1 / 4), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0), (0), (1 / 4), (0), (1 / 4)⟩ : Box) 0 = (⟨(1 / 4), (3 / 8), (1 / 4), (1 / 2), (-1 / 4), (0), (0), (1 / 4), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0), (0), (1 / 4), (0), (1 / 4)⟩ : Box) 0 = (⟨(3 / 8), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0), (0), (1 / 4), (0), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0), (0), (1 / 4), (0), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover2RRLRRLLRLLRRRLLL) (hr.symm ▸ cover2RRLRRLLRLLRRRLLR)

private def cover2RRLRRLLRLLRRRLRTree : Tree :=
  (Tree.witness (-60607241 / 100000000) true)

private theorem cover2RRLRRLLRLLRRRLR : Exterior true false true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0), (0), (1 / 4), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0), (0), (1 / 4), (1 / 4), (1 / 2)⟩ : Box) 0 cover2RRLRRLLRLLRRRLRTree (by decide +kernel)


private theorem cover2RRLRRLLRLLRRRL : Exterior true false true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0), (0), (1 / 4), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0), (0), (1 / 4), (0), (1 / 2)⟩ : Box) 4 = (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0), (0), (1 / 4), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0), (0), (1 / 4), (0), (1 / 2)⟩ : Box) 4 = (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0), (0), (1 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0), (0), (1 / 4), (0), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover2RRLRRLLRLLRRRLL) (hr.symm ▸ cover2RRLRRLLRLLRRRLR)

private def cover2RRLRRLLRLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-37 / 64) true)
          (Tree.witness (-192 / 83) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-25 / 48) true)
                (Tree.split
                  (Tree.witness (-53 / 96) true)
                  (Tree.split
                    (Tree.witness (-17 / 32) true)
                    (Tree.witness (-192 / 85) false))))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-13 / 24) true))
          (Tree.witness (-192 / 83) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (-53 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 85) false)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-33 / 64) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-17 / 32) true)
                  (Tree.split
                    (Tree.witness (-49 / 96) true)
                    (Tree.witness (-96 / 95) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-103 / 192) true)
                    (Tree.witness (-96 / 95) true))
                  (Tree.witness (-192 / 187) true)))
              (Tree.witness (-19 / 32) true))
            (Tree.witness (-49 / 96) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.split
                (Tree.witness (-12 / 5) false)
                (Tree.split
                  (Tree.witness (-19 / 32) true)
                  (Tree.witness (-24 / 23) true))))
            (Tree.split
              (Tree.witness (-96 / 41) false)
              (Tree.witness (-53 / 96) true))))))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover2RRLRRLLRLLRRRR : Exterior true false true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) 4 cover2RRLRRLLRLLRRRRTree (by decide +kernel)


private theorem cover2RRLRRLLRLLRRR : Exterior true false true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 = (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0), (0), (1 / 4), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 = (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover2RRLRRLLRLLRRRL) (hr.symm ▸ cover2RRLRRLLRLLRRRR)


private theorem cover2RRLRRLLRLLRR : Exterior true false true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 = (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 = (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover2RRLRRLLRLLRRL) (hr.symm ▸ cover2RRLRRLLRLLRRR)


private theorem cover2RRLRRLLRLLR : Exterior true false true (⟨(1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 = (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 = (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover2RRLRRLLRLLRL) (hr.symm ▸ cover2RRLRRLLRLLRR)


private theorem cover2RRLRRLLRLL : Exterior true false true (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(0), (1 / 4), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover2RRLRRLLRLLL) (hr.symm ▸ cover2RRLRRLLRLLR)

private def cover2RRLRRLLRLRTree : Tree :=
  (Tree.witness (-60607241 / 100000000) true)

private theorem cover2RRLRRLLRLR : Exterior true false true (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 0 cover2RRLRRLLRLRTree (by decide +kernel)


private theorem cover2RRLRRLLRL : Exterior true false true (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover2RRLRRLLRLL) (hr.symm ▸ cover2RRLRRLLRLR)

private def cover2RRLRRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-17 / 32) true)
      (Tree.split
        (Tree.witness (-113 / 192) true)
        (Tree.split
          (Tree.witness (-107 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-103 / 192) true)
                (Tree.split
                  (Tree.witness (-107 / 192) true)
                  (Tree.split
                    (Tree.witness (-35 / 64) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-192 / 79) false)
                        (Tree.witness (-7 / 12) true))
                      (Tree.witness (-35 / 64) true)))))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-55 / 96) true)))))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover2RRLRRLLRR : Exterior true false true (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) 4 cover2RRLRRLLRRTree (by decide +kernel)


private theorem cover2RRLRRLLR : Exterior true false true (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover2RRLRRLLRL) (hr.symm ▸ cover2RRLRRLLRR)


private theorem cover2RRLRRLL : Exterior true false true (⟨(0), (1 / 2), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover2RRLRRLLL) (hr.symm ▸ cover2RRLRRLLR)

public theorem cover2RRLRRLL_checked : Exterior true false true (⟨(0), (1 / 2), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) := cover2RRLRRLL
private def cover5LLRRRRRLRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-3 / 16) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 35) false)
                  (Tree.split
                    (Tree.witness (-35 / 192) true)
                    (Tree.witness (192 / 31) true)))
                (Tree.witness (-41 / 192) true))
              (Tree.witness (-37 / 192) true)))
          (Tree.witness (96 / 17) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (6) true)
              (Tree.witness (-13 / 64) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-13 / 64) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (1 / 6) false)
                          (Tree.witness (-43 / 192) true))
                        (Tree.witness (-13 / 64) true)))
                    (Tree.witness (6) true))
                  (Tree.witness (31 / 192) false))
                (Tree.witness (16 / 3) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-23 / 96) true))))
          (Tree.split
            (Tree.witness (32 / 5) true)
            (Tree.split
              (Tree.witness (32 / 5) true)
              (Tree.split
                (Tree.witness (11 / 64) false)
                (Tree.witness (25000000 / 5300587) true))))))
      (Tree.witness (96 / 53) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-41 / 192) true)
          (Tree.split
            (Tree.witness (-37 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (12 / 7) false)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-5 / 24) true))
              (Tree.witness (-19 / 96) true))))
        (Tree.split
          (Tree.witness (-41 / 192) true)
          (Tree.split
            (Tree.witness (-35 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-19 / 96) true))
              (Tree.witness (15679283 / 100000000) false)))))
      (Tree.witness (-15 / 64) true)))

private theorem cover5LLRRRRRLRLLLL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 2), (1), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 3 cover5LLRRRRRLRLLLLTree (by decide +kernel)

public theorem cover5LLRRRRRLRLLLL_checked : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := cover5LLRRRRRLRLLLL
private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (31 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-96 / 37) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (64 / 13) true)
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (31 / 192) false)
                            (Tree.witness (-64 / 25) true))
                          (Tree.witness (64 / 13) true))
                        (Tree.witness (15679283 / 100000000) false))
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-1638027 / 6250000) true)))))
              (Tree.witness (31 / 192) false)))
          (Tree.witness (15679283 / 100000000) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (25000000 / 5300587) true))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.split
            (Tree.witness (31 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (96 / 19) true)
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (96 / 19) true))))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (96 / 19) true))
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.witness (96 / 19) true))))
          (Tree.witness (15679283 / 100000000) false))))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLLLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) 0 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLLLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (25000000 / 5300587) true)))))
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-1638027 / 6250000) true))))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLLLR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 0 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (1 / 2), (17 / 32), (3 / 16), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (1 / 2), (17 / 32), (3 / 16), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (1 / 2), (17 / 32), (3 / 16), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (1 / 2), (17 / 32), (3 / 16), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLLLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLLLR)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLLRTree : Tree :=
  (Tree.split
    (Tree.witness (15679283 / 100000000) false)
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (31 / 192) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (31 / 192) false))))
      (Tree.witness (15679283 / 100000000) false)))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLLR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (17 / 32), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (17 / 32), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) 4 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) 3 = (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (1 / 2), (17 / 32), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) 3 = (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (17 / 32), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLLR)

public theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLL_checked : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) := cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLL
private def cover5LLRRRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-67 / 192) true)
        (Tree.split
          (Tree.witness (-47 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-77 / 192) true)
                (Tree.witness (32 / 19) false))
              (Tree.witness (-43 / 96) true))
            (Tree.witness (-11 / 24) true))))
      (Tree.split
        (Tree.witness (192 / 107) false)
        (Tree.split
          (Tree.witness (-49 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.witness (16 / 9) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 43) true)
                  (Tree.witness (-13 / 24) true))
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (-5 / 12) true)))))
    (Tree.split
      (Tree.witness (-41 / 96) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-25 / 48) true)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.witness (-47 / 96) true)
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (-11 / 24) true)))
        (Tree.witness (-35 / 64) true))))

private theorem cover5LLRRRRRRLR : Exterior false true false (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 0 cover5LLRRRRRRLRTree (by decide +kernel)

public theorem cover5LLRRRRRRLR_checked : Exterior false true false (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := cover5LLRRRRRRLR
private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 18699419) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-8 / 3) true)
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.witness (-115 / 192) true))))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-50000000 / 18699419) true))))))
        (Tree.witness (-50000000 / 18699419) true)))
    (Tree.split
      (Tree.witness (-50000000 / 18699419) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRLLLL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRLLLRTree : Tree :=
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
                  (Tree.witness (-50000000 / 18699419) true)))
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-8 / 3) true))))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-8 / 3) true)
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-50000000 / 18699419) true))))
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.witness (-50000000 / 18699419) true)))
    (Tree.split
      (Tree.witness (-8 / 3) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-29 / 48) true)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-1638027 / 6250000) true)))
                  (Tree.split
                    (Tree.witness (-115 / 192) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-1638027 / 6250000) true)))))
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-8 / 3) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-115 / 192) true)
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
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
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.witness (15679283 / 100000000) false))))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-1638027 / 6250000) true))))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRLLLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) 0 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRLLL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (15 / 64), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (15 / 64), (1 / 4)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (15 / 64), (1 / 4)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (15 / 64), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRLLLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-50000000 / 18699419) true)))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-50000000 / 18699419) true))))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-50000000 / 18699419) true)))
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-8 / 3) true)))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRLLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) 4 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRLL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (1 / 2), (65 / 128), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (1 / 2), (65 / 128), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) 3 = (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (1 / 2), (65 / 128), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) 3 = (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (1 / 2), (65 / 128), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRLLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRLRTree : Tree :=
  (Tree.witness (-50000000 / 18699419) true)

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (65 / 128), (33 / 64), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (65 / 128), (33 / 64), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) 3 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) 2 = (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (1 / 2), (65 / 128), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) 2 = (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (65 / 128), (33 / 64), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRLR)

public theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRL_checked : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) := cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.witness (-50000000 / 18699419) true))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLRLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-50000000 / 18699419) true)))
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-50000000 / 18699419) true)))
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-50000000 / 18699419) true))))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.witness (-50000000 / 18699419) true))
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
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (25000000 / 5300587) true)))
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
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.witness (-60607241 / 100000000) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLRLRL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (9 / 16), (145 / 256), (65 / 256), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (9 / 16), (145 / 256), (65 / 256), (33 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLRLRRTree : Tree :=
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
              (Tree.witness (-60607241 / 100000000) true))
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
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true)))))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLRLRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (9 / 16), (145 / 256), (65 / 256), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (9 / 16), (145 / 256), (65 / 256), (33 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLRLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (9 / 16), (145 / 256), (65 / 256), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (9 / 16), (145 / 256), (65 / 256), (33 / 128)⟩ : Box) 0 = (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (9 / 16), (145 / 256), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (9 / 16), (145 / 256), (65 / 256), (33 / 128)⟩ : Box) 0 = (⟨(-91 / 512), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (9 / 16), (145 / 256), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (9 / 16), (145 / 256), (65 / 256), (33 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (9 / 16), (145 / 256), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (9 / 16), (145 / 256), (1 / 4), (33 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (9 / 16), (145 / 256), (1 / 4), (33 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (9 / 16), (145 / 256), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (9 / 16), (145 / 256), (1 / 4), (33 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (-60607241 / 100000000) true)))
          Tree.localLeaf)
        (Tree.witness (-50000000 / 18699419) true))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLRRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-50000000 / 18699419) true))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        Tree.localLeaf
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.witness (-50000000 / 18699419) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLRRRLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (131 / 256), (33 / 64), (145 / 256), (73 / 128), (65 / 256), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (131 / 256), (33 / 64), (145 / 256), (73 / 128), (65 / 256), (33 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLRRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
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
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      Tree.localLeaf
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLRRRLRL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-199 / 512), (-99 / 256), (131 / 256), (263 / 512), (145 / 256), (73 / 128), (65 / 256), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-199 / 512), (-99 / 256), (131 / 256), (263 / 512), (145 / 256), (73 / 128), (65 / 256), (33 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLRRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLRRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (-29 / 48) true)
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (-50000000 / 18699419) true)))
        (Tree.split
          (Tree.witness (-17 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-60607241 / 100000000) true)))))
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
              (Tree.split
                (Tree.split
                  (Tree.witness (-17 / 64) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-50000000 / 18699419) true)))
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLRRRLRR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-199 / 512), (-99 / 256), (263 / 512), (33 / 64), (145 / 256), (73 / 128), (65 / 256), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-199 / 512), (-99 / 256), (263 / 512), (33 / 64), (145 / 256), (73 / 128), (65 / 256), (33 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLRRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLRRRLR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-199 / 512), (-99 / 256), (131 / 256), (33 / 64), (145 / 256), (73 / 128), (65 / 256), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-199 / 512), (-99 / 256), (131 / 256), (33 / 64), (145 / 256), (73 / 128), (65 / 256), (33 / 128)⟩ : Box) 2 = (⟨(-23 / 128), (-91 / 512), (-199 / 512), (-99 / 256), (131 / 256), (263 / 512), (145 / 256), (73 / 128), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-199 / 512), (-99 / 256), (131 / 256), (33 / 64), (145 / 256), (73 / 128), (65 / 256), (33 / 128)⟩ : Box) 2 = (⟨(-23 / 128), (-91 / 512), (-199 / 512), (-99 / 256), (263 / 512), (33 / 64), (145 / 256), (73 / 128), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-199 / 512), (-99 / 256), (131 / 256), (33 / 64), (145 / 256), (73 / 128), (65 / 256), (33 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLRRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLRRRL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (145 / 256), (73 / 128), (65 / 256), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (145 / 256), (73 / 128), (65 / 256), (33 / 128)⟩ : Box) 1 = (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (131 / 256), (33 / 64), (145 / 256), (73 / 128), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (145 / 256), (73 / 128), (65 / 256), (33 / 128)⟩ : Box) 1 = (⟨(-23 / 128), (-91 / 512), (-199 / 512), (-99 / 256), (131 / 256), (33 / 64), (145 / 256), (73 / 128), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (145 / 256), (73 / 128), (65 / 256), (33 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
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
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            Tree.localLeaf
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (-50000000 / 18699419) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (25000000 / 5300587) true)))))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-60607241 / 100000000) true)))))
        (Tree.split
          (Tree.split
            Tree.localLeaf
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
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-60607241 / 100000000) true))))))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLRRRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (145 / 256), (73 / 128), (65 / 256), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (145 / 256), (73 / 128), (65 / 256), (33 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLRRR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (145 / 256), (73 / 128), (65 / 256), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (145 / 256), (73 / 128), (65 / 256), (33 / 128)⟩ : Box) 0 = (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (145 / 256), (73 / 128), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (145 / 256), (73 / 128), (65 / 256), (33 / 128)⟩ : Box) 0 = (⟨(-91 / 512), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (145 / 256), (73 / 128), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (145 / 256), (73 / 128), (65 / 256), (33 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLRR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (145 / 256), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (145 / 256), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (145 / 256), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (145 / 256), (73 / 128), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (145 / 256), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 3 = (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (9 / 16), (145 / 256), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 3 = (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (145 / 256), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLRR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLR_checked : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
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
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.witness (-48 / 37) false))
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.witness (192 / 41) true)))
          (Tree.witness (192 / 41) true))
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (192 / 41) true)))))
      (Tree.witness (-50000000 / 38852541) false)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.witness (-192 / 149) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 149) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 149) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-192 / 149) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-48 / 37) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-192 / 149) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-192 / 149) false))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.witness (-192 / 149) false)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRLLLLL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-97 / 256), (-193 / 512), (133 / 256), (267 / 512), (151 / 256), (303 / 512), (17 / 64), (137 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-181 / 1024), (-97 / 256), (-193 / 512), (133 / 256), (267 / 512), (151 / 256), (303 / 512), (17 / 64), (137 / 512)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRLLLLRLTree : Tree :=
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
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true))))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-48 / 37) false)
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.witness (-192 / 149) false)
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRLLLLRL : Exterior false true false (⟨(-181 / 1024), (-45 / 256), (-97 / 256), (-387 / 1024), (133 / 256), (267 / 512), (151 / 256), (303 / 512), (17 / 64), (137 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-181 / 1024), (-45 / 256), (-97 / 256), (-387 / 1024), (133 / 256), (267 / 512), (151 / 256), (303 / 512), (17 / 64), (137 / 512)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRLLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRLLLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-39 / 64) true))
                (Tree.witness (-39 / 64) true))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.witness (-39 / 64) true))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-48 / 37) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.witness (-39 / 64) true)))
            (Tree.split
              (Tree.witness (-39 / 64) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-39 / 64) true)))))
          (Tree.witness (-39 / 64) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-39 / 64) true))
        (Tree.witness (-39 / 64) true)))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRLLLLRRLL : Exterior false true false (⟨(-181 / 1024), (-45 / 256), (-387 / 1024), (-193 / 512), (133 / 256), (533 / 1024), (151 / 256), (605 / 1024), (17 / 64), (137 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-181 / 1024), (-45 / 256), (-387 / 1024), (-193 / 512), (133 / 256), (533 / 1024), (151 / 256), (605 / 1024), (17 / 64), (137 / 512)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRLLLLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRLLLLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-39 / 64) true)))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-48 / 37) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-39 / 64) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-39 / 64) true)))))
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
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.witness (-39 / 64) true)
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
                  (Tree.witness (-39 / 64) true))
                (Tree.witness (-59 / 96) true)))
            (Tree.witness (5 / 32) false))
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRLLLLRRLR : Exterior false true false (⟨(-181 / 1024), (-45 / 256), (-387 / 1024), (-193 / 512), (133 / 256), (533 / 1024), (605 / 1024), (303 / 512), (17 / 64), (137 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-181 / 1024), (-45 / 256), (-387 / 1024), (-193 / 512), (133 / 256), (533 / 1024), (605 / 1024), (303 / 512), (17 / 64), (137 / 512)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRLLLLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRLLLLRRL : Exterior false true false (⟨(-181 / 1024), (-45 / 256), (-387 / 1024), (-193 / 512), (133 / 256), (533 / 1024), (151 / 256), (303 / 512), (17 / 64), (137 / 512)⟩ : Box) := by
  have hl : left (⟨(-181 / 1024), (-45 / 256), (-387 / 1024), (-193 / 512), (133 / 256), (533 / 1024), (151 / 256), (303 / 512), (17 / 64), (137 / 512)⟩ : Box) 3 = (⟨(-181 / 1024), (-45 / 256), (-387 / 1024), (-193 / 512), (133 / 256), (533 / 1024), (151 / 256), (605 / 1024), (17 / 64), (137 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-181 / 1024), (-45 / 256), (-387 / 1024), (-193 / 512), (133 / 256), (533 / 1024), (151 / 256), (303 / 512), (17 / 64), (137 / 512)⟩ : Box) 3 = (⟨(-181 / 1024), (-45 / 256), (-387 / 1024), (-193 / 512), (133 / 256), (533 / 1024), (605 / 1024), (303 / 512), (17 / 64), (137 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-181 / 1024), (-45 / 256), (-387 / 1024), (-193 / 512), (133 / 256), (533 / 1024), (151 / 256), (303 / 512), (17 / 64), (137 / 512)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRLLLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRLLLLRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRLLLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-39 / 64) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-39 / 64) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-192 / 149) false)))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-39 / 64) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-60607241 / 100000000) true)))))
    (Tree.split
      (Tree.witness (-192 / 149) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-50000000 / 38852541) false)))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-39 / 64) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-39 / 64) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRLLLLRRR : Exterior false true false (⟨(-181 / 1024), (-45 / 256), (-387 / 1024), (-193 / 512), (533 / 1024), (267 / 512), (151 / 256), (303 / 512), (17 / 64), (137 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-181 / 1024), (-45 / 256), (-387 / 1024), (-193 / 512), (533 / 1024), (267 / 512), (151 / 256), (303 / 512), (17 / 64), (137 / 512)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRLLLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRLLLLRR : Exterior false true false (⟨(-181 / 1024), (-45 / 256), (-387 / 1024), (-193 / 512), (133 / 256), (267 / 512), (151 / 256), (303 / 512), (17 / 64), (137 / 512)⟩ : Box) := by
  have hl : left (⟨(-181 / 1024), (-45 / 256), (-387 / 1024), (-193 / 512), (133 / 256), (267 / 512), (151 / 256), (303 / 512), (17 / 64), (137 / 512)⟩ : Box) 2 = (⟨(-181 / 1024), (-45 / 256), (-387 / 1024), (-193 / 512), (133 / 256), (533 / 1024), (151 / 256), (303 / 512), (17 / 64), (137 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-181 / 1024), (-45 / 256), (-387 / 1024), (-193 / 512), (133 / 256), (267 / 512), (151 / 256), (303 / 512), (17 / 64), (137 / 512)⟩ : Box) 2 = (⟨(-181 / 1024), (-45 / 256), (-387 / 1024), (-193 / 512), (533 / 1024), (267 / 512), (151 / 256), (303 / 512), (17 / 64), (137 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-181 / 1024), (-45 / 256), (-387 / 1024), (-193 / 512), (133 / 256), (267 / 512), (151 / 256), (303 / 512), (17 / 64), (137 / 512)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRLLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRLLLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRLLLLR : Exterior false true false (⟨(-181 / 1024), (-45 / 256), (-97 / 256), (-193 / 512), (133 / 256), (267 / 512), (151 / 256), (303 / 512), (17 / 64), (137 / 512)⟩ : Box) := by
  have hl : left (⟨(-181 / 1024), (-45 / 256), (-97 / 256), (-193 / 512), (133 / 256), (267 / 512), (151 / 256), (303 / 512), (17 / 64), (137 / 512)⟩ : Box) 1 = (⟨(-181 / 1024), (-45 / 256), (-97 / 256), (-387 / 1024), (133 / 256), (267 / 512), (151 / 256), (303 / 512), (17 / 64), (137 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-181 / 1024), (-45 / 256), (-97 / 256), (-193 / 512), (133 / 256), (267 / 512), (151 / 256), (303 / 512), (17 / 64), (137 / 512)⟩ : Box) 1 = (⟨(-181 / 1024), (-45 / 256), (-387 / 1024), (-193 / 512), (133 / 256), (267 / 512), (151 / 256), (303 / 512), (17 / 64), (137 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-181 / 1024), (-45 / 256), (-97 / 256), (-193 / 512), (133 / 256), (267 / 512), (151 / 256), (303 / 512), (17 / 64), (137 / 512)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRLLLL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (133 / 256), (267 / 512), (151 / 256), (303 / 512), (17 / 64), (137 / 512)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (133 / 256), (267 / 512), (151 / 256), (303 / 512), (17 / 64), (137 / 512)⟩ : Box) 0 = (⟨(-91 / 512), (-181 / 1024), (-97 / 256), (-193 / 512), (133 / 256), (267 / 512), (151 / 256), (303 / 512), (17 / 64), (137 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (133 / 256), (267 / 512), (151 / 256), (303 / 512), (17 / 64), (137 / 512)⟩ : Box) 0 = (⟨(-181 / 1024), (-45 / 256), (-97 / 256), (-193 / 512), (133 / 256), (267 / 512), (151 / 256), (303 / 512), (17 / 64), (137 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (133 / 256), (267 / 512), (151 / 256), (303 / 512), (17 / 64), (137 / 512)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRLLLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRLLLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (133 / 256), (267 / 512), (151 / 256), (303 / 512), (137 / 512), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (133 / 256), (267 / 512), (151 / 256), (303 / 512), (137 / 512), (69 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRLLL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (133 / 256), (267 / 512), (151 / 256), (303 / 512), (17 / 64), (69 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (133 / 256), (267 / 512), (151 / 256), (303 / 512), (17 / 64), (69 / 256)⟩ : Box) 4 = (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (133 / 256), (267 / 512), (151 / 256), (303 / 512), (17 / 64), (137 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (133 / 256), (267 / 512), (151 / 256), (303 / 512), (17 / 64), (69 / 256)⟩ : Box) 4 = (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (133 / 256), (267 / 512), (151 / 256), (303 / 512), (137 / 512), (69 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (133 / 256), (267 / 512), (151 / 256), (303 / 512), (17 / 64), (69 / 256)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 149) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-192 / 149) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-50000000 / 38852541) false)))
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
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-192 / 149) false))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (-192 / 149) false)))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 149) false)
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-39 / 64) true)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.witness (-192 / 149) false)))))
            (Tree.witness (-48 / 37) false)))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRLLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRLL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (133 / 256), (267 / 512), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (133 / 256), (267 / 512), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 3 = (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (133 / 256), (267 / 512), (151 / 256), (303 / 512), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (133 / 256), (267 / 512), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 3 = (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (133 / 256), (267 / 512), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-192 / 149) false)
      (Tree.split
        (Tree.witness (-17 / 64) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-48 / 37) false)))))
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-192 / 149) false))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (267 / 512), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (267 / 512), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 2 = (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (133 / 256), (267 / 512), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 2 = (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (267 / 512), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.witness (-39 / 64) true))
              (Tree.witness (192 / 41) true)))
          (Tree.witness (192 / 41) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 149) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 149) false)
                    (Tree.witness (192 / 41) true))
                  (Tree.witness (-48 / 37) false))
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.witness (-39 / 64) true))))
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.split
                    (Tree.witness (-192 / 149) false)
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.witness (192 / 41) true)))))
      (Tree.witness (-48 / 37) false))
    (Tree.split
      (Tree.witness (192 / 41) true)
      (Tree.witness (-48 / 37) false)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRLLLL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (151 / 256), (303 / 512), (17 / 64), (137 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-181 / 1024), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (151 / 256), (303 / 512), (17 / 64), (137 / 512)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-39 / 64) true)
      (Tree.split
        (Tree.witness (192 / 41) true)
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.witness (-39 / 64) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.witness (192 / 41) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.witness (-39 / 64) true)))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 41) true)
                      (Tree.witness (-48 / 37) false))
                    (Tree.witness (192 / 41) true))
                  (Tree.witness (-39 / 64) true))))
            (Tree.witness (-59 / 96) true))
          (Tree.witness (-39 / 64) true))
        (Tree.witness (-59 / 96) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-39 / 64) true))
                  (Tree.witness (-39 / 64) true))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-48 / 37) false)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-39 / 64) true)))
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.witness (192 / 41) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-39 / 64) true))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-39 / 64) true)))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-39 / 64) true)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.witness (-39 / 64) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRLLLRLL : Exterior false true false (⟨(-181 / 1024), (-45 / 256), (-193 / 512), (-385 / 1024), (133 / 256), (533 / 1024), (151 / 256), (303 / 512), (17 / 64), (137 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-181 / 1024), (-45 / 256), (-193 / 512), (-385 / 1024), (133 / 256), (533 / 1024), (151 / 256), (303 / 512), (17 / 64), (137 / 512)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRLLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRLLLRLRTree : Tree :=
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
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-48 / 37) false))
            (Tree.witness (-39 / 64) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-39 / 64) true)
              (Tree.witness (-48 / 37) false))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.witness (-39 / 64) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRLLLRLR : Exterior false true false (⟨(-181 / 1024), (-45 / 256), (-193 / 512), (-385 / 1024), (533 / 1024), (267 / 512), (151 / 256), (303 / 512), (17 / 64), (137 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-181 / 1024), (-45 / 256), (-193 / 512), (-385 / 1024), (533 / 1024), (267 / 512), (151 / 256), (303 / 512), (17 / 64), (137 / 512)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRLLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRLLLRL : Exterior false true false (⟨(-181 / 1024), (-45 / 256), (-193 / 512), (-385 / 1024), (133 / 256), (267 / 512), (151 / 256), (303 / 512), (17 / 64), (137 / 512)⟩ : Box) := by
  have hl : left (⟨(-181 / 1024), (-45 / 256), (-193 / 512), (-385 / 1024), (133 / 256), (267 / 512), (151 / 256), (303 / 512), (17 / 64), (137 / 512)⟩ : Box) 2 = (⟨(-181 / 1024), (-45 / 256), (-193 / 512), (-385 / 1024), (133 / 256), (533 / 1024), (151 / 256), (303 / 512), (17 / 64), (137 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-181 / 1024), (-45 / 256), (-193 / 512), (-385 / 1024), (133 / 256), (267 / 512), (151 / 256), (303 / 512), (17 / 64), (137 / 512)⟩ : Box) 2 = (⟨(-181 / 1024), (-45 / 256), (-193 / 512), (-385 / 1024), (533 / 1024), (267 / 512), (151 / 256), (303 / 512), (17 / 64), (137 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-181 / 1024), (-45 / 256), (-193 / 512), (-385 / 1024), (133 / 256), (267 / 512), (151 / 256), (303 / 512), (17 / 64), (137 / 512)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRLLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (25000000 / 5300587) true)))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRLLLRR : Exterior false true false (⟨(-181 / 1024), (-45 / 256), (-385 / 1024), (-3 / 8), (133 / 256), (267 / 512), (151 / 256), (303 / 512), (17 / 64), (137 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-181 / 1024), (-45 / 256), (-385 / 1024), (-3 / 8), (133 / 256), (267 / 512), (151 / 256), (303 / 512), (17 / 64), (137 / 512)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRLLLR : Exterior false true false (⟨(-181 / 1024), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (151 / 256), (303 / 512), (17 / 64), (137 / 512)⟩ : Box) := by
  have hl : left (⟨(-181 / 1024), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (151 / 256), (303 / 512), (17 / 64), (137 / 512)⟩ : Box) 1 = (⟨(-181 / 1024), (-45 / 256), (-193 / 512), (-385 / 1024), (133 / 256), (267 / 512), (151 / 256), (303 / 512), (17 / 64), (137 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-181 / 1024), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (151 / 256), (303 / 512), (17 / 64), (137 / 512)⟩ : Box) 1 = (⟨(-181 / 1024), (-45 / 256), (-385 / 1024), (-3 / 8), (133 / 256), (267 / 512), (151 / 256), (303 / 512), (17 / 64), (137 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-181 / 1024), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (151 / 256), (303 / 512), (17 / 64), (137 / 512)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRLLL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (151 / 256), (303 / 512), (17 / 64), (137 / 512)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (151 / 256), (303 / 512), (17 / 64), (137 / 512)⟩ : Box) 0 = (⟨(-91 / 512), (-181 / 1024), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (151 / 256), (303 / 512), (17 / 64), (137 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (151 / 256), (303 / 512), (17 / 64), (137 / 512)⟩ : Box) 0 = (⟨(-181 / 1024), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (151 / 256), (303 / 512), (17 / 64), (137 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (151 / 256), (303 / 512), (17 / 64), (137 / 512)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRLLRTree : Tree :=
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
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (192 / 41) true))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (192 / 41) true)))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.split
                      (Tree.witness (-48 / 37) false)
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
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-1638027 / 6250000) true))))))
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.witness (192 / 41) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRLLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (151 / 256), (303 / 512), (137 / 512), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (151 / 256), (303 / 512), (137 / 512), (69 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRLL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (151 / 256), (303 / 512), (17 / 64), (69 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (151 / 256), (303 / 512), (17 / 64), (69 / 256)⟩ : Box) 4 = (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (151 / 256), (303 / 512), (17 / 64), (137 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (151 / 256), (303 / 512), (17 / 64), (69 / 256)⟩ : Box) 4 = (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (151 / 256), (303 / 512), (137 / 512), (69 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (151 / 256), (303 / 512), (17 / 64), (69 / 256)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (192 / 41) true))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.witness (-48 / 37) false)))))
        (Tree.split
          (Tree.witness (-192 / 149) false)
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-48 / 37) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-48 / 37) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-48 / 37) false))))))
      (Tree.witness (-192 / 149) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.witness (192 / 41) true))
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.witness (-48 / 37) false))
              (Tree.witness (192 / 41) true)))))
      (Tree.witness (-192 / 149) false)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRLRLL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (17 / 64), (137 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-181 / 1024), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (17 / 64), (137 / 512)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRLRLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-192 / 149) false))
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.witness (-39 / 64) true)))
                (Tree.split
                  (Tree.witness (5 / 32) false)
                  (Tree.witness (-39 / 64) true))))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-192 / 149) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-39 / 64) true)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.witness (15679283 / 100000000) false))))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.witness (5 / 32) false)
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-59 / 96) true))))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.witness (-39 / 64) true))
              (Tree.witness (192 / 41) true))
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.witness (-1638027 / 6250000) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-39 / 64) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-39 / 64) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.witness (-39 / 64) true)))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (192 / 41) true))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-59 / 96) true)))))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRLRLRLLL : Exterior false true false (⟨(-181 / 1024), (-45 / 256), (-193 / 512), (-385 / 1024), (133 / 256), (533 / 1024), (303 / 512), (607 / 1024), (17 / 64), (137 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-181 / 1024), (-45 / 256), (-193 / 512), (-385 / 1024), (133 / 256), (533 / 1024), (303 / 512), (607 / 1024), (17 / 64), (137 / 512)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRLRLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRLRLRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (15679283 / 100000000) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (192 / 41) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (5 / 32) false)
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
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-39 / 64) true)))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRLRLRLLR : Exterior false true false (⟨(-181 / 1024), (-45 / 256), (-193 / 512), (-385 / 1024), (133 / 256), (533 / 1024), (607 / 1024), (19 / 32), (17 / 64), (137 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-181 / 1024), (-45 / 256), (-193 / 512), (-385 / 1024), (133 / 256), (533 / 1024), (607 / 1024), (19 / 32), (17 / 64), (137 / 512)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRLRLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRLRLRLL : Exterior false true false (⟨(-181 / 1024), (-45 / 256), (-193 / 512), (-385 / 1024), (133 / 256), (533 / 1024), (303 / 512), (19 / 32), (17 / 64), (137 / 512)⟩ : Box) := by
  have hl : left (⟨(-181 / 1024), (-45 / 256), (-193 / 512), (-385 / 1024), (133 / 256), (533 / 1024), (303 / 512), (19 / 32), (17 / 64), (137 / 512)⟩ : Box) 3 = (⟨(-181 / 1024), (-45 / 256), (-193 / 512), (-385 / 1024), (133 / 256), (533 / 1024), (303 / 512), (607 / 1024), (17 / 64), (137 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-181 / 1024), (-45 / 256), (-193 / 512), (-385 / 1024), (133 / 256), (533 / 1024), (303 / 512), (19 / 32), (17 / 64), (137 / 512)⟩ : Box) 3 = (⟨(-181 / 1024), (-45 / 256), (-193 / 512), (-385 / 1024), (133 / 256), (533 / 1024), (607 / 1024), (19 / 32), (17 / 64), (137 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-181 / 1024), (-45 / 256), (-193 / 512), (-385 / 1024), (133 / 256), (533 / 1024), (303 / 512), (19 / 32), (17 / 64), (137 / 512)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRLRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRLRLRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRLRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.witness (-48 / 37) false)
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
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.witness (-192 / 149) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-59 / 96) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (5 / 32) false))
            (Tree.witness (-192 / 149) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-39 / 64) true)
              (Tree.witness (-48 / 37) false))
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRLRLRLR : Exterior false true false (⟨(-181 / 1024), (-45 / 256), (-193 / 512), (-385 / 1024), (533 / 1024), (267 / 512), (303 / 512), (19 / 32), (17 / 64), (137 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-181 / 1024), (-45 / 256), (-193 / 512), (-385 / 1024), (533 / 1024), (267 / 512), (303 / 512), (19 / 32), (17 / 64), (137 / 512)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRLRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRLRLRL : Exterior false true false (⟨(-181 / 1024), (-45 / 256), (-193 / 512), (-385 / 1024), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (17 / 64), (137 / 512)⟩ : Box) := by
  have hl : left (⟨(-181 / 1024), (-45 / 256), (-193 / 512), (-385 / 1024), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (17 / 64), (137 / 512)⟩ : Box) 2 = (⟨(-181 / 1024), (-45 / 256), (-193 / 512), (-385 / 1024), (133 / 256), (533 / 1024), (303 / 512), (19 / 32), (17 / 64), (137 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-181 / 1024), (-45 / 256), (-193 / 512), (-385 / 1024), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (17 / 64), (137 / 512)⟩ : Box) 2 = (⟨(-181 / 1024), (-45 / 256), (-193 / 512), (-385 / 1024), (533 / 1024), (267 / 512), (303 / 512), (19 / 32), (17 / 64), (137 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-181 / 1024), (-45 / 256), (-193 / 512), (-385 / 1024), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (17 / 64), (137 / 512)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRLRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.witness (-39 / 64) true))
            (Tree.witness (25000000 / 5300587) true))))
      (Tree.split
        (Tree.witness (-39 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-39 / 64) true)
                  (Tree.witness (192 / 41) true))
                (Tree.split
                  (Tree.witness (-48 / 37) false)
                  (Tree.split
                    (Tree.witness (-48 / 37) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (5 / 32) false)
                        (Tree.witness (-48 / 37) false))
                      (Tree.witness (192 / 41) true))))))
            (Tree.witness (192 / 41) true))
          (Tree.split
            (Tree.split
              (Tree.witness (5 / 32) false)
              (Tree.split
                (Tree.witness (-39 / 64) true)
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.witness (-59 / 96) true))))))
    (Tree.split
      (Tree.witness (-39 / 64) true)
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRLRLRR : Exterior false true false (⟨(-181 / 1024), (-45 / 256), (-385 / 1024), (-3 / 8), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (17 / 64), (137 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-181 / 1024), (-45 / 256), (-385 / 1024), (-3 / 8), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (17 / 64), (137 / 512)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRLRLR : Exterior false true false (⟨(-181 / 1024), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (17 / 64), (137 / 512)⟩ : Box) := by
  have hl : left (⟨(-181 / 1024), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (17 / 64), (137 / 512)⟩ : Box) 1 = (⟨(-181 / 1024), (-45 / 256), (-193 / 512), (-385 / 1024), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (17 / 64), (137 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-181 / 1024), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (17 / 64), (137 / 512)⟩ : Box) 1 = (⟨(-181 / 1024), (-45 / 256), (-385 / 1024), (-3 / 8), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (17 / 64), (137 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-181 / 1024), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (17 / 64), (137 / 512)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRLRL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (17 / 64), (137 / 512)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (17 / 64), (137 / 512)⟩ : Box) 0 = (⟨(-91 / 512), (-181 / 1024), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (17 / 64), (137 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (17 / 64), (137 / 512)⟩ : Box) 0 = (⟨(-181 / 1024), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (17 / 64), (137 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (17 / 64), (137 / 512)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRLRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.witness (192 / 41) true)
      (Tree.split
        (Tree.witness (192 / 41) true)
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRLRRL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (137 / 512), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-181 / 1024), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (137 / 512), (69 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRLRRRLTree : Tree :=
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
                  (Tree.witness (-59 / 96) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-39 / 64) true)
                  (Tree.witness (-1638027 / 6250000) true))))))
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
                  (Tree.witness (-48 / 37) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-48 / 37) false)
                  (Tree.witness (-1638027 / 6250000) true))))))
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRLRRRL : Exterior false true false (⟨(-181 / 1024), (-45 / 256), (-193 / 512), (-385 / 1024), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (137 / 512), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-181 / 1024), (-45 / 256), (-193 / 512), (-385 / 1024), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (137 / 512), (69 / 256)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192 / 41) true)
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.witness (-48 / 37) false)))
            (Tree.witness (192 / 41) true))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.witness (-39 / 64) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-59 / 96) true)))))
            (Tree.witness (192 / 41) true)))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.witness (-48 / 37) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-48 / 37) false))
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.witness (-48 / 37) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-39 / 64) true))
                    (Tree.witness (-59 / 96) true))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.witness (192 / 41) true)
                        (Tree.witness (-59 / 96) true)))
                    (Tree.witness (-39 / 64) true))
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-59 / 96) true)
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.witness (-39 / 64) true))))
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRLRRRR : Exterior false true false (⟨(-181 / 1024), (-45 / 256), (-385 / 1024), (-3 / 8), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (137 / 512), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-181 / 1024), (-45 / 256), (-385 / 1024), (-3 / 8), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (137 / 512), (69 / 256)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRLRRR : Exterior false true false (⟨(-181 / 1024), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (137 / 512), (69 / 256)⟩ : Box) := by
  have hl : left (⟨(-181 / 1024), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (137 / 512), (69 / 256)⟩ : Box) 1 = (⟨(-181 / 1024), (-45 / 256), (-193 / 512), (-385 / 1024), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (137 / 512), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-181 / 1024), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (137 / 512), (69 / 256)⟩ : Box) 1 = (⟨(-181 / 1024), (-45 / 256), (-385 / 1024), (-3 / 8), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (137 / 512), (69 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-181 / 1024), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (137 / 512), (69 / 256)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRLRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (137 / 512), (69 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (137 / 512), (69 / 256)⟩ : Box) 0 = (⟨(-91 / 512), (-181 / 1024), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (137 / 512), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (137 / 512), (69 / 256)⟩ : Box) 0 = (⟨(-181 / 1024), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (137 / 512), (69 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (137 / 512), (69 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 4 = (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (17 / 64), (137 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 4 = (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (137 / 512), (69 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 3 = (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (151 / 256), (303 / 512), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 3 = (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (303 / 512), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-48 / 37) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 149) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-48 / 37) false))
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (192 / 41) true)))
          (Tree.witness (-50000000 / 38852541) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.witness (-39 / 64) true))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-48 / 37) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (192 / 41) true))
            (Tree.split
              (Tree.witness (-39 / 64) true)
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-39 / 64) true))
                  (Tree.witness (192 / 41) true)))))
          (Tree.witness (-39 / 64) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRRL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (267 / 512), (67 / 128), (151 / 256), (303 / 512), (17 / 64), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (267 / 512), (67 / 128), (151 / 256), (303 / 512), (17 / 64), (69 / 256)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (-50000000 / 38852541) false)
    (Tree.split
      (Tree.witness (-48 / 37) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-192 / 149) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (192 / 41) true))
                (Tree.split
                  (Tree.witness (-17 / 64) true)
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.witness (-39 / 64) true)))))
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.witness (-192 / 149) false)))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 41) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-48 / 37) false)
                          (Tree.witness (-59 / 96) true))
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.witness (-48 / 37) false))))))
          (Tree.witness (-192 / 149) false)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (267 / 512), (67 / 128), (303 / 512), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (267 / 512), (67 / 128), (303 / 512), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (267 / 512), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (267 / 512), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 3 = (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (267 / 512), (67 / 128), (151 / 256), (303 / 512), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (267 / 512), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 3 = (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (267 / 512), (67 / 128), (303 / 512), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (267 / 512), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 2 = (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 2 = (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (267 / 512), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 1 = (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 1 = (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 0 = (⟨(-23 / 128), (-91 / 512), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 0 = (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRRTree : Tree :=
  (Tree.witness (-17 / 64) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (69 / 256), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (69 / 256), (35 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRRR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRR_checked : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRRR

end CFM.Six.PhaseCover
