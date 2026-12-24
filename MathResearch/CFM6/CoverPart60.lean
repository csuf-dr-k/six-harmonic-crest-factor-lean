module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover2RRLLLLLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-151 / 192) true)
    (Tree.witness (-21 / 32) true))

private theorem cover2RRLLLLLRL : Exterior true false true (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 cover2RRLLLLLRLTree (by decide +kernel)

private def cover2RRLLLLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-173 / 192) true)
            (Tree.split
              (Tree.witness (-12 / 7) false)
              (Tree.witness (-169 / 192) true)))
          (Tree.split
            (Tree.witness (-16 / 9) false)
            (Tree.split
              (Tree.witness (-96 / 55) false)
              (Tree.split
                (Tree.witness (-96 / 53) false)
                (Tree.witness (-185 / 192) true)))))
        (Tree.witness (-11 / 12) true))
      (Tree.witness (-59 / 64) true))
    (Tree.witness (-59 / 64) true))

private theorem cover2RRLLLLLRRL : Exterior true false true (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 cover2RRLLLLLRRLTree (by decide +kernel)

private def cover2RRLLLLLRRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-32 / 19) false)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.split
              (Tree.witness (-12 / 7) false)
              (Tree.witness (-17 / 32) true)))
          (Tree.witness (-192 / 109) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 37) false)
                  (Tree.witness (-5 / 6) true))
                (Tree.witness (-163 / 192) true))
              (Tree.witness (-37 / 64) true))
            (Tree.split
              (Tree.witness (-192 / 107) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1 / 2) true)
                  (Tree.witness (16 / 13) false))
                (Tree.split
                  (Tree.witness (-101 / 192) true)
                  (Tree.split
                    (Tree.witness (16 / 13) false)
                    (Tree.split
                      (Tree.witness (-157 / 192) true)
                      (Tree.witness (-64 / 35) false)))))))
          (Tree.split
            (Tree.witness (-51 / 64) true)
            (Tree.witness (-192 / 109) false))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-89 / 192) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-163 / 192) true)
                      (Tree.witness (-16 / 9) false))
                    (Tree.witness (-43 / 48) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-23 / 48) true)
                    (Tree.witness (-57 / 64) true))
                  (Tree.witness (-43 / 48) true)))
              (Tree.witness (-9 / 16) true)))
          (Tree.witness (-45 / 64) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-173 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-103 / 192) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-79 / 96) true)
                      (Tree.split
                        (Tree.witness (-173 / 192) true)
                        (Tree.witness (-9 / 16) true)))
                    (Tree.witness (-85 / 96) true)))
                (Tree.split
                  (Tree.witness (-35 / 64) true)
                  (Tree.witness (-57 / 64) true)))))
          (Tree.witness (-7 / 8) true))))
    (Tree.witness (-109 / 192) true))

private theorem cover2RRLLLLLRRRLLLL : Exterior true false true (⟨(0), (1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (0)⟩ : Box) 4 cover2RRLLLLLRRRLLLLTree (by decide +kernel)

private def cover2RRLLLLLRRRLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 37) false)
          (Tree.witness (-1 / 2) true))
        (Tree.witness (-7 / 16) true))
      (Tree.witness (-192 / 109) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-16 / 9) false)
          (Tree.split
            (Tree.witness (-64 / 35) false)
            (Tree.split
              (Tree.witness (-31 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-64 / 35) false)
                    (Tree.witness (-33 / 64) true))
                  (Tree.witness (-29 / 64) true))
                (Tree.witness (-96 / 53) false)))))
        (Tree.witness (-32 / 17) false))
      (Tree.witness (-192 / 107) false)))

private theorem cover2RRLLLLLRRRLLLRLL : Exterior true false true (⟨(0), (1 / 8), (0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 8), (0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) 1 cover2RRLLLLLRRRLLLRLLTree (by decide +kernel)

private def cover2RRLLLLLRRRLLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-16 / 9) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-89 / 192) true)
                (Tree.witness (-192 / 109) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-29 / 32) true)
                  (Tree.split
                    (Tree.witness (-91 / 96) true)
                    (Tree.witness (-91 / 192) true)))
                (Tree.witness (-15 / 16) true))))
          (Tree.witness (-49 / 96) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-79 / 192) true)
            (Tree.split
              (Tree.witness (-43 / 96) true)
              (Tree.witness (-192 / 101) false)))
          (Tree.witness (-1 / 2) true)))
      (Tree.witness (-64 / 35) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-24 / 13) false)
            (Tree.witness (-91 / 96) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-23 / 48) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-43 / 48) true)
                    (Tree.witness (-101 / 192) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-24 / 13) false)
                      (Tree.witness (-15 / 16) true))
                    (Tree.witness (-97 / 192) true)))
                (Tree.split
                  (Tree.witness (-55 / 64) true)
                  (Tree.witness (-192 / 103) false))))
            (Tree.split
              (Tree.split
                (Tree.witness (-31 / 64) true)
                (Tree.split
                  (Tree.witness (-169 / 192) true)
                  (Tree.split
                    (Tree.witness (-91 / 96) true)
                    (Tree.witness (-103 / 192) true))))
              (Tree.split
                (Tree.split
                  (Tree.witness (-7 / 8) true)
                  (Tree.split
                    (Tree.witness (-23 / 24) true)
                    (Tree.witness (-1 / 2) true)))
                (Tree.witness (-181 / 192) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (-24 / 13) false)
            (Tree.witness (-91 / 96) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-23 / 48) true)
              (Tree.split
                (Tree.witness (-43 / 96) true)
                (Tree.witness (-192 / 103) false)))
            (Tree.split
              (Tree.witness (-89 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-31 / 32) true)
                    (Tree.witness (-95 / 192) true))
                  (Tree.witness (-43 / 96) true))
                (Tree.split
                  (Tree.witness (-181 / 192) true)
                  (Tree.witness (-64 / 33) false)))))))
      (Tree.witness (-192 / 103) false)))

private theorem cover2RRLLLLLRRRLLLRLR : Exterior true false true (⟨(1 / 8), (1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound true false true (⟨(1 / 8), (1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) 1 cover2RRLLLLLRRRLLLRLRTree (by decide +kernel)


private theorem cover2RRLLLLLRRRLLLRL : Exterior true false true (⟨(0), (1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) 0 = (⟨(0), (1 / 8), (0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) 0 = (⟨(1 / 8), (1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) 0 (hl.symm ▸ cover2RRLLLLLRRRLLLRLL) (hr.symm ▸ cover2RRLLLLLRRRLLLRLR)

private def cover2RRLLLLLRRRLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-17 / 32) true)
      (Tree.split
        (Tree.witness (-49 / 96) true)
        (Tree.split
          (Tree.witness (-23 / 48) true)
          (Tree.witness (-23 / 48) true))))
    (Tree.split
      (Tree.witness (-35 / 64) true)
      (Tree.split
        (Tree.witness (-25 / 48) true)
        (Tree.split
          (Tree.witness (-103 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-95 / 192) true)
              (Tree.split
                (Tree.witness (-17 / 32) true)
                (Tree.split
                  (Tree.witness (-33 / 64) true)
                  (Tree.witness (-192 / 101) false))))
            (Tree.witness (-7 / 12) true))))))

private theorem cover2RRLLLLLRRRLLLRR : Exterior true false true (⟨(0), (1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 4), (0)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 4), (0)⟩ : Box) 0 cover2RRLLLLLRRRLLLRRTree (by decide +kernel)


private theorem cover2RRLLLLLRRRLLLR : Exterior true false true (⟨(0), (1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) 4 = (⟨(0), (1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) 4 = (⟨(0), (1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) 4 (hl.symm ▸ cover2RRLLLLLRRRLLLRL) (hr.symm ▸ cover2RRLLLLLRRRLLLRR)


private theorem cover2RRLLLLLRRRLLL : Exterior true false true (⟨(0), (1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 3 = (⟨(0), (1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 3 = (⟨(0), (1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 3 (hl.symm ▸ cover2RRLLLLLRRRLLLL) (hr.symm ▸ cover2RRLLLLLRRRLLLR)

private def cover2RRLLLLLRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-96 / 53) false)
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.split
      (Tree.witness (-16 / 9) false)
      (Tree.split
        (Tree.witness (-32 / 17) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-95 / 192) true))
            (Tree.witness (-64 / 35) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-143 / 192) true)
              (Tree.witness (-96 / 49) false))
            (Tree.witness (-24 / 13) false))))))

private theorem cover2RRLLLLLRRRLLR : Exterior true false true (⟨(0), (1 / 4), (0), (1 / 4), (-1 / 4), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 4), (0), (1 / 4), (-1 / 4), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 3 cover2RRLLLLLRRRLLRTree (by decide +kernel)


private theorem cover2RRLLLLLRRRLL : Exterior true false true (⟨(0), (1 / 4), (0), (1 / 4), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (0), (1 / 4), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 = (⟨(0), (1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (0), (1 / 4), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 = (⟨(0), (1 / 4), (0), (1 / 4), (-1 / 4), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (0), (1 / 4), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 (hl.symm ▸ cover2RRLLLLLRRRLLL) (hr.symm ▸ cover2RRLLLLLRRRLLR)

private def cover2RRLLLLLRRRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-83 / 96) true)
              (Tree.witness (192 / 151) false))
            (Tree.split
              (Tree.witness (-7 / 8) true)
              (Tree.split
                (Tree.witness (64 / 51) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (24 / 19) false)
                    (Tree.witness (-83 / 96) true))
                  (Tree.witness (16 / 13) false)))))
          (Tree.witness (-163 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 67) true)
            (Tree.split
              (Tree.witness (-179 / 192) true)
              (Tree.witness (96 / 35) true)))
          (Tree.witness (-43 / 48) true)))
      (Tree.witness (-167 / 192) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (32 / 25) false)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 155) false)
                (Tree.witness (-149 / 192) true))
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.witness (192 / 157) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-17 / 32) true)
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.split
          (Tree.witness (64 / 25) true)
          (Tree.witness (-53 / 64) true)))))

private theorem cover2RRLLLLLRRRLRLL : Exterior true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (0)⟩ : Box) 4 cover2RRLLLLLRRRLRLLTree (by decide +kernel)

private def cover2RRLLLLLRRRLRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-32 / 17) false)
          (Tree.split
            (Tree.witness (48 / 41) false)
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 41) false)
                (Tree.witness (-24 / 13) false))
              (Tree.split
                (Tree.witness (64 / 53) false)
                (Tree.split
                  (Tree.witness (-59 / 64) true)
                  (Tree.witness (-32 / 17) false))))))
        (Tree.split
          (Tree.witness (-192 / 103) false)
          (Tree.split
            (Tree.witness (-192 / 101) false)
            (Tree.split
              (Tree.witness (-48 / 25) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 55) false)
                  (Tree.witness (-96 / 49) false))
                (Tree.witness (-32 / 17) false))))))
      (Tree.witness (-64 / 35) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-23 / 24) true)
          (Tree.witness (48 / 41) false))
        (Tree.split
          (Tree.witness (-187 / 192) true)
          (Tree.split
            (Tree.witness (192 / 167) false)
            (Tree.split
              (Tree.split
                (Tree.witness (8 / 7) false)
                (Tree.witness (-187 / 192) true))
              (Tree.split
                (Tree.witness (64 / 55) false)
                (Tree.witness (-1) true))))))
      (Tree.split
        (Tree.witness (-15 / 16) true)
        (Tree.witness (-32 / 17) false))))

private theorem cover2RRLLLLLRRRLRLRLL : Exterior true false true (⟨(0), (1 / 8), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 8), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) 1 cover2RRLLLLLRRRLRLRLLTree (by decide +kernel)

private def cover2RRLLLLLRRRLRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-47 / 48) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-91 / 96) true)
                    (Tree.witness (192 / 157) false))
                  (Tree.split
                    (Tree.witness (-23 / 24) true)
                    (Tree.witness (192 / 163) false)))
                (Tree.witness (-15 / 16) true))
              (Tree.witness (-15 / 16) true))
            (Tree.witness (-91 / 96) true)))
        (Tree.split
          (Tree.witness (-191 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-185 / 192) true)
                    (Tree.split
                      (Tree.witness (-29 / 64) true)
                      (Tree.split
                        (Tree.witness (-31 / 64) true)
                        (Tree.witness (-23 / 24) true))))
                  (Tree.split
                    (Tree.witness (-64 / 33) false)
                    (Tree.witness (-89 / 192) true)))
                (Tree.witness (-192 / 101) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (48 / 41) false))
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.split
                      (Tree.witness (8 / 7) false)
                      (Tree.witness (-95 / 96) true))))
                (Tree.witness (-95 / 96) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-185 / 192) true)
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.split
                      (Tree.witness (-29 / 64) true)
                      (Tree.witness (-1) true))))
                (Tree.witness (-191 / 192) true))
              (Tree.witness (-1) true)))))
      (Tree.witness (-185 / 192) true))
    (Tree.witness (-31 / 32) true))

private theorem cover2RRLLLLLRRRLRLRLR : Exterior true false true (⟨(1 / 8), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound true false true (⟨(1 / 8), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) 1 cover2RRLLLLLRRRLRLRLRTree (by decide +kernel)


private theorem cover2RRLLLLLRRRLRLRL : Exterior true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) 0 = (⟨(0), (1 / 8), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) 0 = (⟨(1 / 8), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) 0 (hl.symm ▸ cover2RRLLLLLRRRLRLRLL) (hr.symm ▸ cover2RRLLLLLRRRLRLRLR)

private def cover2RRLLLLLRRRLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (8 / 7) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 101) false)
            (Tree.split
              (Tree.witness (-64 / 33) false)
              (Tree.split
                (Tree.witness (6 / 5) false)
                (Tree.witness (-192 / 103) false))))
          (Tree.witness (-35 / 64) true))
        (Tree.split
          (Tree.witness (-48 / 25) false)
          (Tree.witness (-1 / 2) true))))
    (Tree.split
      (Tree.witness (192 / 161) false)
      (Tree.split
        (Tree.witness (64 / 55) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 49) false)
            (Tree.split
              (Tree.witness (-96 / 49) false)
              (Tree.witness (12 / 11) false)))
          (Tree.witness (95 / 96) false)))))

private theorem cover2RRLLLLLRRRLRLRRL : Exterior true false true (⟨(0), (1 / 8), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 4), (0)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 8), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 4), (0)⟩ : Box) 1 cover2RRLLLLLRRRLRLRRLTree (by decide +kernel)

private def cover2RRLLLLLRRRLRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 163) false)
          (Tree.split
            (Tree.witness (-1 / 2) true)
            (Tree.witness (192 / 167) false)))
        (Tree.witness (-55 / 96) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-95 / 192) true)
            (Tree.split
              (Tree.witness (192 / 163) false)
              (Tree.split
                (Tree.witness (48 / 41) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-96 / 49) false)
                    (Tree.split
                      (Tree.witness (-15 / 32) true)
                      (Tree.witness (-191 / 192) true)))
                  (Tree.witness (-97 / 192) true)))))
          (Tree.split
            (Tree.witness (-31 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 163) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (96 / 83) false)
                    (Tree.witness (-191 / 192) true))
                  (Tree.witness (-49 / 96) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-95 / 96) true)
                  (Tree.witness (-97 / 192) true))
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (-1 / 2) true))))))
        (Tree.witness (-13 / 24) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 16) true)
                (Tree.split
                  (Tree.witness (-59 / 64) true)
                  (Tree.witness (-37 / 64) true)))
              (Tree.witness (-175 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-173 / 192) true)
                (Tree.split
                  (Tree.witness (-31 / 32) true)
                  (Tree.witness (-97 / 192) true)))
              (Tree.witness (-91 / 96) true)))
          (Tree.witness (-175 / 192) true))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-2) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-63 / 64) true)
                  (Tree.witness (-53 / 96) true))
                (Tree.witness (-96 / 47) false))
              (Tree.witness (-187 / 192) true))
            (Tree.witness (-187 / 192) true)))
        (Tree.witness (-17 / 32) true))))

private theorem cover2RRLLLLLRRRLRLRRRL : Exterior true false true (⟨(1 / 8), (1 / 4), (1 / 4), (3 / 8), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 4), (0)⟩ : Box) :=
  check_sound true false true (⟨(1 / 8), (1 / 4), (1 / 4), (3 / 8), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 4), (0)⟩ : Box) 2 cover2RRLLLLLRRRLRLRRRLTree (by decide +kernel)

private def cover2RRLLLLLRRRLRLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (32 / 27) false)
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 167) false)
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 83) false)
              (Tree.witness (-31 / 32) true))
            (Tree.witness (48 / 43) false)))
        (Tree.witness (1) false)))
    (Tree.split
      (Tree.split
        (Tree.witness (-181 / 192) true)
        (Tree.witness (48 / 41) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-91 / 96) true)
                (Tree.witness (-192 / 95) false))
              (Tree.witness (-1) true))
            (Tree.witness (-191 / 192) true))
          (Tree.witness (-1) true))
        (Tree.split
          (Tree.witness (8 / 7) false)
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 83) false)
              (Tree.split
                (Tree.witness (-43 / 48) true)
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (-109 / 192) true))))
            (Tree.witness (64 / 57) false))))))

private theorem cover2RRLLLLLRRRLRLRRRR : Exterior true false true (⟨(1 / 8), (1 / 4), (3 / 8), (1 / 2), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 4), (0)⟩ : Box) :=
  check_sound true false true (⟨(1 / 8), (1 / 4), (3 / 8), (1 / 2), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 4), (0)⟩ : Box) 2 cover2RRLLLLLRRRLRLRRRRTree (by decide +kernel)


private theorem cover2RRLLLLLRRRLRLRRR : Exterior true false true (⟨(1 / 8), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 4), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 8), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 4), (0)⟩ : Box) 1 = (⟨(1 / 8), (1 / 4), (1 / 4), (3 / 8), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 8), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 4), (0)⟩ : Box) 1 = (⟨(1 / 8), (1 / 4), (3 / 8), (1 / 2), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 8), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 4), (0)⟩ : Box) 1 (hl.symm ▸ cover2RRLLLLLRRRLRLRRRL) (hr.symm ▸ cover2RRLLLLLRRRLRLRRRR)


private theorem cover2RRLLLLLRRRLRLRR : Exterior true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 4), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 4), (0)⟩ : Box) 0 = (⟨(0), (1 / 8), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 4), (0)⟩ : Box) 0 = (⟨(1 / 8), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 4), (0)⟩ : Box) 0 (hl.symm ▸ cover2RRLLLLLRRRLRLRRL) (hr.symm ▸ cover2RRLLLLLRRRLRLRRR)


private theorem cover2RRLLLLLRRRLRLR : Exterior true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) 4 = (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) 4 = (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) 4 (hl.symm ▸ cover2RRLLLLLRRRLRLRL) (hr.symm ▸ cover2RRLLLLLRRRLRLRR)


private theorem cover2RRLLLLLRRRLRL : Exterior true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 3 = (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 3 = (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 3 (hl.symm ▸ cover2RRLLLLLRRRLRLL) (hr.symm ▸ cover2RRLLLLLRRRLRLR)

private def cover2RRLLLLLRRRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (-51 / 64) true)
    (Tree.split
      (Tree.witness (-61 / 64) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 49) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-89 / 96) true)
                (Tree.witness (8 / 7) false))
              (Tree.witness (-192 / 97) false))
            (Tree.witness (-192 / 103) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-5 / 6) true)
              (Tree.witness (-192 / 95) false))
            (Tree.witness (-61 / 64) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-179 / 192) true)
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.split
                  (Tree.witness (-96 / 47) false)
                  (Tree.witness (-63 / 64) true))))
            (Tree.witness (-191 / 192) true))))))

private theorem cover2RRLLLLLRRRLRR : Exterior true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 3 cover2RRLLLLLRRRLRRTree (by decide +kernel)


private theorem cover2RRLLLLLRRRLR : Exterior true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 = (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 = (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 (hl.symm ▸ cover2RRLLLLLRRRLRL) (hr.symm ▸ cover2RRLLLLLRRRLRR)


private theorem cover2RRLLLLLRRRL : Exterior true false true (⟨(0), (1 / 4), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 = (⟨(0), (1 / 4), (0), (1 / 4), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 = (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 (hl.symm ▸ cover2RRLLLLLRRRLL) (hr.symm ▸ cover2RRLLLLLRRRLR)

private def cover2RRLLLLLRRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-57 / 64) true)
              (Tree.witness (-37 / 64) true)))
          (Tree.witness (-167 / 192) true))
        (Tree.witness (-7 / 8) true))
      (Tree.witness (-17 / 24) true))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover2RRLLLLLRRRRLLL : Exterior true false true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (0)⟩ : Box) 4 cover2RRLLLLLRRRRLLLTree (by decide +kernel)

private def cover2RRLLLLLRRRRLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-85 / 96) true)
                  (Tree.witness (-7 / 16) true))
                (Tree.witness (-179 / 192) true))
              (Tree.witness (-181 / 192) true))
            (Tree.witness (-15 / 16) true))
          (Tree.split
            (Tree.witness (-95 / 192) true)
            (Tree.split
              (Tree.witness (-97 / 192) true)
              (Tree.split
                (Tree.witness (-47 / 96) true)
                (Tree.witness (-89 / 96) true)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-29 / 64) true)
                (Tree.split
                  (Tree.witness (-89 / 96) true)
                  (Tree.witness (-85 / 192) true)))
              (Tree.split
                (Tree.witness (-1 / 48) false)
                (Tree.witness (-47 / 48) true)))
            (Tree.witness (-1 / 32) false))
          (Tree.witness (-29 / 64) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-23 / 24) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-49 / 96) true)
                (Tree.witness (-89 / 96) true))
              (Tree.witness (-179 / 192) true))
            (Tree.witness (-175 / 192) true)))
        (Tree.split
          (Tree.witness (-31 / 32) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1 / 2) true)
                (Tree.witness (-64 / 35) false))
              (Tree.witness (-192 / 101) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-23 / 48) true)
                (Tree.witness (-23 / 24) true))
              (Tree.witness (-187 / 192) true))))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-47 / 48) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-167 / 192) true)
                  (Tree.split
                    (Tree.witness (-23 / 24) true)
                    (Tree.witness (-101 / 192) true)))
                (Tree.witness (-15 / 16) true))
              (Tree.witness (-91 / 96) true))
            (Tree.witness (-181 / 192) true)))
        (Tree.split
          (Tree.witness (-191 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-89 / 192) true)
                (Tree.split
                  (Tree.witness (-15 / 16) true)
                  (Tree.witness (-43 / 96) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-185 / 192) true)
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (-23 / 48) true)))
                (Tree.witness (-191 / 192) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-61 / 64) true)
                  (Tree.witness (-43 / 96) true))
                (Tree.witness (-95 / 96) true))
              (Tree.witness (-1) true)))))
      (Tree.witness (-185 / 192) true)))

private theorem cover2RRLLLLLRRRRLLRLL : Exterior true false true (⟨(1 / 4), (3 / 8), (0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (3 / 8), (0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) 1 cover2RRLLLLLRRRRLLRLLTree (by decide +kernel)

private def cover2RRLLLLLRRRRLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-23 / 24) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-91 / 192) true)
              (Tree.witness (-59 / 64) true))
            (Tree.witness (32 / 3) false)))
        (Tree.witness (-1 / 48) false))
      (Tree.split
        (Tree.witness (-91 / 96) true)
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-23 / 24) true)
                  (Tree.witness (-7 / 192) false))
                (Tree.witness (-95 / 96) true))
              (Tree.witness (-1) true))
            (Tree.witness (-95 / 96) true)))))
    (Tree.witness (-31 / 32) true))

private theorem cover2RRLLLLLRRRRLLRLR : Exterior true false true (⟨(3 / 8), (1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound true false true (⟨(3 / 8), (1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) 1 cover2RRLLLLLRRRRLLRLRTree (by decide +kernel)


private theorem cover2RRLLLLLRRRRLLRL : Exterior true false true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) 0 = (⟨(1 / 4), (3 / 8), (0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) 0 = (⟨(3 / 8), (1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) 0 (hl.symm ▸ cover2RRLLLLLRRRRLLRLL) (hr.symm ▸ cover2RRLLLLLRRRRLLRLR)

private def cover2RRLLLLLRRRRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-103 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-17 / 32) true)
          (Tree.witness (-95 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-9 / 16) true)
              (Tree.witness (-173 / 192) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-25 / 48) true)
                (Tree.split
                  (Tree.witness (-1 / 2) true)
                  (Tree.witness (-187 / 192) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-25 / 48) true)
                  (Tree.witness (-23 / 24) true))
                (Tree.witness (-187 / 192) true)))
            (Tree.witness (-19 / 32) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-25 / 48) true)
        (Tree.split
          (Tree.witness (-55 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-33 / 64) true)
              (Tree.split
                (Tree.witness (-33 / 64) true)
                (Tree.split
                  (Tree.witness (-49 / 96) true)
                  (Tree.witness (-47 / 48) true))))
            (Tree.witness (-115 / 192) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 24) true)
                (Tree.split
                  (Tree.witness (-31 / 64) true)
                  (Tree.witness (-61 / 64) true)))
              (Tree.split
                (Tree.witness (192 / 19) false)
                (Tree.witness (-91 / 96) true)))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-33 / 64) true)
                (Tree.split
                  (Tree.witness (-23 / 48) true)
                  (Tree.witness (-187 / 192) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-1 / 2) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1) true)
                      (Tree.witness (-107 / 192) true))
                    (Tree.witness (-91 / 192) true)))
                (Tree.witness (-187 / 192) true)))
            (Tree.witness (-53 / 96) true)))
        (Tree.split
          (Tree.witness (-151 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-47 / 96) true)
                  (Tree.witness (-1) true))
                (Tree.witness (-1) true))
              (Tree.witness (-191 / 192) true))
            (Tree.witness (-109 / 192) true))))))

private theorem cover2RRLLLLLRRRRLLRR : Exterior true false true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 4), (0)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 4), (0)⟩ : Box) 0 cover2RRLLLLLRRRRLLRRTree (by decide +kernel)


private theorem cover2RRLLLLLRRRRLLR : Exterior true false true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) 4 = (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) 4 = (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) 4 (hl.symm ▸ cover2RRLLLLLRRRRLLRL) (hr.symm ▸ cover2RRLLLLLRRRRLLRR)


private theorem cover2RRLLLLLRRRRLL : Exterior true false true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 3 = (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 3 = (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 3 (hl.symm ▸ cover2RRLLLLLRRRRLLL) (hr.symm ▸ cover2RRLLLLLRRRRLLR)

private def cover2RRLLLLLRRRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-79 / 96) true)
    (Tree.split
      (Tree.witness (-23 / 24) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 103) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-13 / 24) true)
                      (Tree.witness (-181 / 192) true))
                    (Tree.witness (-91 / 96) true)))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-48 / 25) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-31 / 32) true)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (-61 / 64) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-33 / 64) true)
                      (Tree.witness (-63 / 64) true))
                    (Tree.witness (-95 / 96) true))
                  (Tree.witness (-187 / 192) true))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (-173 / 192) true))
          (Tree.witness (-151 / 192) true)))))

private theorem cover2RRLLLLLRRRRLR : Exterior true false true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 3 cover2RRLLLLLRRRRLRTree (by decide +kernel)


private theorem cover2RRLLLLLRRRRL : Exterior true false true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 = (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 = (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 (hl.symm ▸ cover2RRLLLLLRRRRLL) (hr.symm ▸ cover2RRLLLLLRRRRLR)

private def cover2RRLLLLLRRRRRLLTree : Tree :=
  (Tree.witness (-149 / 192) true)

private theorem cover2RRLLLLLRRRRRLL : Exterior true false true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (0)⟩ : Box) 4 cover2RRLLLLLRRRRRLLTree (by decide +kernel)

private def cover2RRLLLLLRRRRRLRLTree : Tree :=
  (Tree.witness (-63 / 64) true)

private theorem cover2RRLLLLLRRRRRLRL : Exterior true false true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) 0 cover2RRLLLLLRRRRRLRLTree (by decide +kernel)

private def cover2RRLLLLLRRRRRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-47 / 96) true)
                (Tree.witness (-175 / 192) true))
              (Tree.split
                (Tree.witness (192 / 163) false)
                (Tree.witness (-23 / 24) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-59 / 64) true)
                  (Tree.split
                    (Tree.witness (-95 / 96) true)
                    (Tree.witness (-53 / 96) true)))
                (Tree.witness (-23 / 24) true))
              (Tree.witness (-31 / 32) true)))
          (Tree.witness (-37 / 64) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-31 / 64) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-191 / 192) true)
                    (Tree.witness (-13 / 24) true))
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (-17 / 32) true))))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (-1 / 2) true))
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (-95 / 192) true)))
                (Tree.witness (-63 / 64) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (-101 / 192) true))
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (-25 / 48) true)))
                (Tree.witness (-63 / 64) true))
              (Tree.witness (-1) true)))
          (Tree.witness (-17 / 32) true)))
      (Tree.split
        (Tree.witness (-19 / 24) true)
        (Tree.split
          (Tree.witness (-47 / 48) true)
          (Tree.split
            (Tree.witness (-49 / 96) true)
            (Tree.split
              (Tree.witness (-109 / 192) true)
              (Tree.split
                (Tree.witness (-33 / 64) true)
                (Tree.witness (-191 / 192) true)))))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-23 / 24) true)
          (Tree.witness (64 / 53) false))
        (Tree.split
          (Tree.witness (-191 / 192) true)
          (Tree.witness (8 / 7) false)))
      (Tree.split
        (Tree.witness (-89 / 96) true)
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 29) false)
                (Tree.witness (-95 / 96) true))
              (Tree.witness (-47 / 48) true))
            (Tree.witness (-191 / 192) true))))))

private theorem cover2RRLLLLLRRRRRLRRL : Exterior true false true (⟨(1 / 4), (3 / 8), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 4), (0)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (3 / 8), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 4), (0)⟩ : Box) 1 cover2RRLLLLLRRRRRLRRLTree (by decide +kernel)

private def cover2RRLLLLLRRRRRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-185 / 192) true)
          (Tree.split
            (Tree.witness (-9 / 16) true)
            (Tree.split
              (Tree.witness (-113 / 192) true)
              (Tree.split
                (Tree.witness (64 / 53) false)
                (Tree.witness (-23 / 24) true)))))
        (Tree.split
          (Tree.witness (-191 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-13 / 24) true)
              (Tree.split
                (Tree.witness (-49 / 96) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (-109 / 192) true)))))
            (Tree.split
              (Tree.witness (-101 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 55) false)
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (-13 / 24) true)))
                (Tree.witness (-95 / 96) true))))))
      (Tree.split
        (Tree.witness (-179 / 192) true)
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-13 / 24) true)
              (Tree.witness (-191 / 192) true))
            (Tree.witness (-63 / 64) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.witness (48 / 41) false))
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 41) false)
                (Tree.witness (-1) true))
              (Tree.witness (-1) true))
            (Tree.witness (-1) true))))
      (Tree.witness (-191 / 192) true)))

private theorem cover2RRLLLLLRRRRRLRRR : Exterior true false true (⟨(3 / 8), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 4), (0)⟩ : Box) :=
  check_sound true false true (⟨(3 / 8), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 4), (0)⟩ : Box) 1 cover2RRLLLLLRRRRRLRRRTree (by decide +kernel)


private theorem cover2RRLLLLLRRRRRLRR : Exterior true false true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 4), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 4), (0)⟩ : Box) 0 = (⟨(1 / 4), (3 / 8), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 4), (0)⟩ : Box) 0 = (⟨(3 / 8), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 4), (0)⟩ : Box) 0 (hl.symm ▸ cover2RRLLLLLRRRRRLRRL) (hr.symm ▸ cover2RRLLLLLRRRRRLRRR)


private theorem cover2RRLLLLLRRRRRLR : Exterior true false true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) 4 = (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) 4 = (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) 4 (hl.symm ▸ cover2RRLLLLLRRRRRLRL) (hr.symm ▸ cover2RRLLLLLRRRRRLRR)


private theorem cover2RRLLLLLRRRRRL : Exterior true false true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 3 = (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 3 = (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 3 (hl.symm ▸ cover2RRLLLLLRRRRRLL) (hr.symm ▸ cover2RRLLLLLRRRRRLR)

private def cover2RRLLLLLRRRRRRTree : Tree :=
  (Tree.witness (-175 / 192) true)

private theorem cover2RRLLLLLRRRRRR : Exterior true false true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 3 cover2RRLLLLLRRRRRRTree (by decide +kernel)


private theorem cover2RRLLLLLRRRRR : Exterior true false true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 = (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 = (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 (hl.symm ▸ cover2RRLLLLLRRRRRL) (hr.symm ▸ cover2RRLLLLLRRRRRR)


private theorem cover2RRLLLLLRRRR : Exterior true false true (⟨(1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 = (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 = (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 (hl.symm ▸ cover2RRLLLLLRRRRL) (hr.symm ▸ cover2RRLLLLLRRRRR)


private theorem cover2RRLLLLLRRR : Exterior true false true (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 = (⟨(0), (1 / 4), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 (hl.symm ▸ cover2RRLLLLLRRRL) (hr.symm ▸ cover2RRLLLLLRRRR)


private theorem cover2RRLLLLLRR : Exterior true false true (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover2RRLLLLLRRL) (hr.symm ▸ cover2RRLLLLLRRR)


private theorem cover2RRLLLLLR : Exterior true false true (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover2RRLLLLLRL) (hr.symm ▸ cover2RRLLLLLRR)

public theorem cover2RRLLLLLR_checked : Exterior true false true (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) := cover2RRLLLLLR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-50000000 / 38852541) false)
    (Tree.split
      (Tree.witness (-192 / 149) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.witness (-50000000 / 38852541) false))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (33 / 128), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (33 / 128), (133 / 512)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRLTree : Tree :=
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
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (-192 / 149) false)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-50000000 / 38852541) false))))))
      (Tree.witness (-50000000 / 38852541) false)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRLLLLLTree : Tree :=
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
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.witness (-50000000 / 38852541) false)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRLLLLL : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-49 / 128), (-391 / 1024), (33 / 64), (529 / 1024), (149 / 256), (597 / 1024), (133 / 512), (267 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-365 / 2048), (-49 / 128), (-391 / 1024), (33 / 64), (529 / 1024), (149 / 256), (597 / 1024), (133 / 512), (267 / 1024)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 149) false)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-39 / 64) true)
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
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-50000000 / 38852541) false))))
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
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-192 / 149) false))
                (Tree.witness (-50000000 / 38852541) false))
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
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-39 / 64) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 149) false)
            (Tree.witness (-39 / 64) true))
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
                    (Tree.witness (-1638027 / 6250000) true))))))))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.witness (-192 / 149) false))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRLLLLR : Exterior false true false (⟨(-365 / 2048), (-91 / 512), (-49 / 128), (-391 / 1024), (33 / 64), (529 / 1024), (149 / 256), (597 / 1024), (133 / 512), (267 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-365 / 2048), (-91 / 512), (-49 / 128), (-391 / 1024), (33 / 64), (529 / 1024), (149 / 256), (597 / 1024), (133 / 512), (267 / 1024)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRLLLL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (33 / 64), (529 / 1024), (149 / 256), (597 / 1024), (133 / 512), (267 / 1024)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (33 / 64), (529 / 1024), (149 / 256), (597 / 1024), (133 / 512), (267 / 1024)⟩ : Box) 0 = (⟨(-183 / 1024), (-365 / 2048), (-49 / 128), (-391 / 1024), (33 / 64), (529 / 1024), (149 / 256), (597 / 1024), (133 / 512), (267 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (33 / 64), (529 / 1024), (149 / 256), (597 / 1024), (133 / 512), (267 / 1024)⟩ : Box) 0 = (⟨(-365 / 2048), (-91 / 512), (-49 / 128), (-391 / 1024), (33 / 64), (529 / 1024), (149 / 256), (597 / 1024), (133 / 512), (267 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (33 / 64), (529 / 1024), (149 / 256), (597 / 1024), (133 / 512), (267 / 1024)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRLLLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRLLLR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (33 / 64), (529 / 1024), (149 / 256), (597 / 1024), (267 / 1024), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (33 / 64), (529 / 1024), (149 / 256), (597 / 1024), (267 / 1024), (67 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRLLL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (33 / 64), (529 / 1024), (149 / 256), (597 / 1024), (133 / 512), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (33 / 64), (529 / 1024), (149 / 256), (597 / 1024), (133 / 512), (67 / 256)⟩ : Box) 4 = (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (33 / 64), (529 / 1024), (149 / 256), (597 / 1024), (133 / 512), (267 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (33 / 64), (529 / 1024), (149 / 256), (597 / 1024), (133 / 512), (67 / 256)⟩ : Box) 4 = (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (33 / 64), (529 / 1024), (149 / 256), (597 / 1024), (267 / 1024), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (33 / 64), (529 / 1024), (149 / 256), (597 / 1024), (133 / 512), (67 / 256)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-192 / 149) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 149) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (5 / 32) false))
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
                      (Tree.witness (-1638027 / 6250000) true))))))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-50000000 / 38852541) false))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRLLR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (33 / 64), (529 / 1024), (597 / 1024), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (33 / 64), (529 / 1024), (597 / 1024), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRLL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (33 / 64), (529 / 1024), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (33 / 64), (529 / 1024), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 3 = (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (33 / 64), (529 / 1024), (149 / 256), (597 / 1024), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (33 / 64), (529 / 1024), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 3 = (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (33 / 64), (529 / 1024), (597 / 1024), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (33 / 64), (529 / 1024), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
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
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-50000000 / 38852541) false))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRLR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (529 / 1024), (265 / 512), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (529 / 1024), (265 / 512), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 2 = (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (33 / 64), (529 / 1024), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 2 = (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (529 / 1024), (265 / 512), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.witness (192 / 41) true))
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.witness (-192 / 149) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.witness (-50000000 / 38852541) false))
                (Tree.witness (192 / 41) true)))))
        (Tree.witness (-50000000 / 38852541) false))
      (Tree.split
        (Tree.witness (192 / 41) true)
        (Tree.witness (-50000000 / 38852541) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-1638027 / 6250000) true))))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-192 / 149) false)
                        (Tree.witness (-39 / 64) true))
                      (Tree.witness (-1638027 / 6250000) true)))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-50000000 / 38852541) false)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.witness (-192 / 149) false)))
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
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
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-39 / 64) true)))))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-39 / 64) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRRLLL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (149 / 256), (597 / 1024), (133 / 512), (267 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (149 / 256), (597 / 1024), (133 / 512), (267 / 1024)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.witness (-192 / 149) false)
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (192 / 41) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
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
                    (Tree.witness (-39 / 64) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-1638027 / 6250000) true)))
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (25000000 / 5300587) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRRLLR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (149 / 256), (597 / 1024), (267 / 1024), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (149 / 256), (597 / 1024), (267 / 1024), (67 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRRLL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (149 / 256), (597 / 1024), (133 / 512), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (149 / 256), (597 / 1024), (133 / 512), (67 / 256)⟩ : Box) 4 = (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (149 / 256), (597 / 1024), (133 / 512), (267 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (149 / 256), (597 / 1024), (133 / 512), (67 / 256)⟩ : Box) 4 = (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (149 / 256), (597 / 1024), (267 / 1024), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (149 / 256), (597 / 1024), (133 / 512), (67 / 256)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRRLRLLTree : Tree :=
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
                (Tree.witness (192 / 41) true)
                (Tree.witness (-50000000 / 38852541) false)))))
        (Tree.witness (-192 / 149) false))
      (Tree.witness (-50000000 / 38852541) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (192 / 41) true))
        (Tree.witness (-192 / 149) false))
      (Tree.witness (-50000000 / 38852541) false)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRRLRLL : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (597 / 1024), (299 / 512), (133 / 512), (267 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-365 / 2048), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (597 / 1024), (299 / 512), (133 / 512), (267 / 1024)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRRLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-39 / 64) true)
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
                  (Tree.witness (-192 / 149) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-192 / 149) false))
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 149) false)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (192 / 41) true)))
              (Tree.witness (-192 / 149) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.split
                (Tree.witness (-39 / 64) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.split
              (Tree.split
                (Tree.witness (-39 / 64) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-39 / 64) true))
                    (Tree.witness (-39 / 64) true))))
              (Tree.witness (-60607241 / 100000000) true)))))
      (Tree.split
        (Tree.witness (5 / 32) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (5 / 32) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (5 / 32) false))
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-192 / 149) false)))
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
              (Tree.witness (-39 / 64) true))))))
    (Tree.witness (-192 / 149) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRRLRLRL : Exterior false true false (⟨(-365 / 2048), (-91 / 512), (-391 / 1024), (-781 / 2048), (33 / 64), (529 / 1024), (597 / 1024), (299 / 512), (133 / 512), (267 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-365 / 2048), (-91 / 512), (-391 / 1024), (-781 / 2048), (33 / 64), (529 / 1024), (597 / 1024), (299 / 512), (133 / 512), (267 / 1024)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRRLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRRLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (192 / 41) true)))
              (Tree.witness (-192 / 149) false))
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-39 / 64) true))))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRRLRLRR : Exterior false true false (⟨(-365 / 2048), (-91 / 512), (-781 / 2048), (-195 / 512), (33 / 64), (529 / 1024), (597 / 1024), (299 / 512), (133 / 512), (267 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-365 / 2048), (-91 / 512), (-781 / 2048), (-195 / 512), (33 / 64), (529 / 1024), (597 / 1024), (299 / 512), (133 / 512), (267 / 1024)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRRLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRRLRLR : Exterior false true false (⟨(-365 / 2048), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (597 / 1024), (299 / 512), (133 / 512), (267 / 1024)⟩ : Box) := by
  have hl : left (⟨(-365 / 2048), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (597 / 1024), (299 / 512), (133 / 512), (267 / 1024)⟩ : Box) 1 = (⟨(-365 / 2048), (-91 / 512), (-391 / 1024), (-781 / 2048), (33 / 64), (529 / 1024), (597 / 1024), (299 / 512), (133 / 512), (267 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-365 / 2048), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (597 / 1024), (299 / 512), (133 / 512), (267 / 1024)⟩ : Box) 1 = (⟨(-365 / 2048), (-91 / 512), (-781 / 2048), (-195 / 512), (33 / 64), (529 / 1024), (597 / 1024), (299 / 512), (133 / 512), (267 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-365 / 2048), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (597 / 1024), (299 / 512), (133 / 512), (267 / 1024)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRRLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRRLRL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (597 / 1024), (299 / 512), (133 / 512), (267 / 1024)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (597 / 1024), (299 / 512), (133 / 512), (267 / 1024)⟩ : Box) 0 = (⟨(-183 / 1024), (-365 / 2048), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (597 / 1024), (299 / 512), (133 / 512), (267 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (597 / 1024), (299 / 512), (133 / 512), (267 / 1024)⟩ : Box) 0 = (⟨(-365 / 2048), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (597 / 1024), (299 / 512), (133 / 512), (267 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (597 / 1024), (299 / 512), (133 / 512), (267 / 1024)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRRLRRLTree : Tree :=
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
      (Tree.witness (192 / 41) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 149) false)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRRLRRL : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (597 / 1024), (299 / 512), (267 / 1024), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-365 / 2048), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (597 / 1024), (299 / 512), (267 / 1024), (67 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRRLRRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.split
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
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-39 / 64) true))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 149) false)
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
              (Tree.witness (-192 / 149) false))))
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRRLRRRL : Exterior false true false (⟨(-365 / 2048), (-91 / 512), (-391 / 1024), (-781 / 2048), (33 / 64), (529 / 1024), (597 / 1024), (299 / 512), (267 / 1024), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-365 / 2048), (-91 / 512), (-391 / 1024), (-781 / 2048), (33 / 64), (529 / 1024), (597 / 1024), (299 / 512), (267 / 1024), (67 / 256)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRRLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRRLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192 / 41) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 149) false)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (192 / 41) true)))
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-39 / 64) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-39 / 64) true))
                    (Tree.witness (-39 / 64) true))
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.witness (192 / 41) true)))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (-39 / 64) true))
          (Tree.witness (-39 / 64) true))
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (25000000 / 5300587) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 149) false)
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
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (192 / 41) true))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (192 / 41) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRRLRRRR : Exterior false true false (⟨(-365 / 2048), (-91 / 512), (-781 / 2048), (-195 / 512), (33 / 64), (529 / 1024), (597 / 1024), (299 / 512), (267 / 1024), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-365 / 2048), (-91 / 512), (-781 / 2048), (-195 / 512), (33 / 64), (529 / 1024), (597 / 1024), (299 / 512), (267 / 1024), (67 / 256)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRRLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRRLRRR : Exterior false true false (⟨(-365 / 2048), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (597 / 1024), (299 / 512), (267 / 1024), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-365 / 2048), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (597 / 1024), (299 / 512), (267 / 1024), (67 / 256)⟩ : Box) 1 = (⟨(-365 / 2048), (-91 / 512), (-391 / 1024), (-781 / 2048), (33 / 64), (529 / 1024), (597 / 1024), (299 / 512), (267 / 1024), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-365 / 2048), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (597 / 1024), (299 / 512), (267 / 1024), (67 / 256)⟩ : Box) 1 = (⟨(-365 / 2048), (-91 / 512), (-781 / 2048), (-195 / 512), (33 / 64), (529 / 1024), (597 / 1024), (299 / 512), (267 / 1024), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-365 / 2048), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (597 / 1024), (299 / 512), (267 / 1024), (67 / 256)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRRLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRRLRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (597 / 1024), (299 / 512), (267 / 1024), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (597 / 1024), (299 / 512), (267 / 1024), (67 / 256)⟩ : Box) 0 = (⟨(-183 / 1024), (-365 / 2048), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (597 / 1024), (299 / 512), (267 / 1024), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (597 / 1024), (299 / 512), (267 / 1024), (67 / 256)⟩ : Box) 0 = (⟨(-365 / 2048), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (597 / 1024), (299 / 512), (267 / 1024), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (597 / 1024), (299 / 512), (267 / 1024), (67 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRRLR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (597 / 1024), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (597 / 1024), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 4 = (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (597 / 1024), (299 / 512), (133 / 512), (267 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (597 / 1024), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 4 = (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (597 / 1024), (299 / 512), (267 / 1024), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (597 / 1024), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRRL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 3 = (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (149 / 256), (597 / 1024), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 3 = (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (597 / 1024), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.witness (-192 / 149) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (192 / 41) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 149) false)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-50000000 / 38852541) false)))))
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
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
                  (Tree.witness (-192 / 149) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-50000000 / 38852541) false))
                    (Tree.witness (-60607241 / 100000000) true))))
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.split
                    (Tree.witness (-192 / 149) false)
                    (Tree.witness (-39 / 64) true)))))
            (Tree.witness (-50000000 / 38852541) false))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (529 / 1024), (265 / 512), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (529 / 1024), (265 / 512), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 2 = (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 2 = (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (529 / 1024), (265 / 512), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 1 = (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 1 = (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 0 = (⟨(-23 / 128), (-183 / 1024), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 0 = (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (33 / 128), (67 / 256)⟩ : Box) 4 = (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (33 / 128), (67 / 256)⟩ : Box) 4 = (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (33 / 128), (67 / 256)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLRLTree : Tree :=
  (Tree.witness (-50000000 / 38852541) false)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLRL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (33 / 128), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (33 / 128), (133 / 512)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLRRLTree : Tree :=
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
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-50000000 / 38852541) false)))))
        (Tree.witness (-192 / 149) false))
      (Tree.witness (-50000000 / 38852541) false)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLRRL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-50000000 / 38852541) false))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.witness (-50000000 / 38852541) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLRRRL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLRRRRLLLTree : Tree :=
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
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-50000000 / 38852541) false))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-50000000 / 38852541) false)))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-50000000 / 38852541) false))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLRRRRLLL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (299 / 512), (599 / 1024), (133 / 512), (267 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (299 / 512), (599 / 1024), (133 / 512), (267 / 1024)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLRRRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLRRRRLLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (192 / 41) true)))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 149) false)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.witness (-192 / 149) false))))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (-192 / 149) false))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLRRRRLLRL : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (299 / 512), (599 / 1024), (267 / 1024), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-365 / 2048), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (299 / 512), (599 / 1024), (267 / 1024), (67 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLRRRRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLRRRRLLRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-50000000 / 38852541) false))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.witness (-192 / 149) false)
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLRRRRLLRRL : Exterior false true false (⟨(-365 / 2048), (-91 / 512), (-391 / 1024), (-781 / 2048), (33 / 64), (529 / 1024), (299 / 512), (599 / 1024), (267 / 1024), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-365 / 2048), (-91 / 512), (-391 / 1024), (-781 / 2048), (33 / 64), (529 / 1024), (299 / 512), (599 / 1024), (267 / 1024), (67 / 256)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLRRRRLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLRRRRLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.witness (192 / 41) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (5 / 32) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (5 / 32) false)))
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (192 / 41) true))))))
      (Tree.witness (-1638027 / 6250000) true))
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
            (Tree.witness (5 / 32) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLRRRRLLRRRL : Exterior false true false (⟨(-365 / 2048), (-91 / 512), (-781 / 2048), (-195 / 512), (33 / 64), (1057 / 2048), (299 / 512), (599 / 1024), (267 / 1024), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-365 / 2048), (-91 / 512), (-781 / 2048), (-195 / 512), (33 / 64), (1057 / 2048), (299 / 512), (599 / 1024), (267 / 1024), (67 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLRRRRLLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLRRRRLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 149) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-39 / 64) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-50000000 / 38852541) false))))
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-39 / 64) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.witness (-1638027 / 6250000) true)))))))
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (-192 / 149) false)
          (Tree.split
            (Tree.witness (5 / 32) false)
            (Tree.witness (-50000000 / 38852541) false))))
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
              (Tree.witness (-1638027 / 6250000) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLRRRRLLRRRR : Exterior false true false (⟨(-365 / 2048), (-91 / 512), (-781 / 2048), (-195 / 512), (1057 / 2048), (529 / 1024), (299 / 512), (599 / 1024), (267 / 1024), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-365 / 2048), (-91 / 512), (-781 / 2048), (-195 / 512), (1057 / 2048), (529 / 1024), (299 / 512), (599 / 1024), (267 / 1024), (67 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLRRRRLLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLRRRRLLRRR : Exterior false true false (⟨(-365 / 2048), (-91 / 512), (-781 / 2048), (-195 / 512), (33 / 64), (529 / 1024), (299 / 512), (599 / 1024), (267 / 1024), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-365 / 2048), (-91 / 512), (-781 / 2048), (-195 / 512), (33 / 64), (529 / 1024), (299 / 512), (599 / 1024), (267 / 1024), (67 / 256)⟩ : Box) 2 = (⟨(-365 / 2048), (-91 / 512), (-781 / 2048), (-195 / 512), (33 / 64), (1057 / 2048), (299 / 512), (599 / 1024), (267 / 1024), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-365 / 2048), (-91 / 512), (-781 / 2048), (-195 / 512), (33 / 64), (529 / 1024), (299 / 512), (599 / 1024), (267 / 1024), (67 / 256)⟩ : Box) 2 = (⟨(-365 / 2048), (-91 / 512), (-781 / 2048), (-195 / 512), (1057 / 2048), (529 / 1024), (299 / 512), (599 / 1024), (267 / 1024), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-365 / 2048), (-91 / 512), (-781 / 2048), (-195 / 512), (33 / 64), (529 / 1024), (299 / 512), (599 / 1024), (267 / 1024), (67 / 256)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLRRRRLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLRRRRLLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLRRRRLLRR : Exterior false true false (⟨(-365 / 2048), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (299 / 512), (599 / 1024), (267 / 1024), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-365 / 2048), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (299 / 512), (599 / 1024), (267 / 1024), (67 / 256)⟩ : Box) 1 = (⟨(-365 / 2048), (-91 / 512), (-391 / 1024), (-781 / 2048), (33 / 64), (529 / 1024), (299 / 512), (599 / 1024), (267 / 1024), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-365 / 2048), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (299 / 512), (599 / 1024), (267 / 1024), (67 / 256)⟩ : Box) 1 = (⟨(-365 / 2048), (-91 / 512), (-781 / 2048), (-195 / 512), (33 / 64), (529 / 1024), (299 / 512), (599 / 1024), (267 / 1024), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-365 / 2048), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (299 / 512), (599 / 1024), (267 / 1024), (67 / 256)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLRRRRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLRRRRLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLRRRRLLR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (299 / 512), (599 / 1024), (267 / 1024), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (299 / 512), (599 / 1024), (267 / 1024), (67 / 256)⟩ : Box) 0 = (⟨(-183 / 1024), (-365 / 2048), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (299 / 512), (599 / 1024), (267 / 1024), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (299 / 512), (599 / 1024), (267 / 1024), (67 / 256)⟩ : Box) 0 = (⟨(-365 / 2048), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (299 / 512), (599 / 1024), (267 / 1024), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (299 / 512), (599 / 1024), (267 / 1024), (67 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLRRRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLRRRRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLRRRRLL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (299 / 512), (599 / 1024), (133 / 512), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (299 / 512), (599 / 1024), (133 / 512), (67 / 256)⟩ : Box) 4 = (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (299 / 512), (599 / 1024), (133 / 512), (267 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (299 / 512), (599 / 1024), (133 / 512), (67 / 256)⟩ : Box) 4 = (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (299 / 512), (599 / 1024), (267 / 1024), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (299 / 512), (599 / 1024), (133 / 512), (67 / 256)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLRRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLRRRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.witness (15679283 / 100000000) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-50000000 / 38852541) false))))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-50000000 / 38852541) false)))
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
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 149) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLRRRRLR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (599 / 1024), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (599 / 1024), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLRRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLRRRRL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) 3 = (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (299 / 512), (599 / 1024), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) 3 = (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (599 / 1024), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLRRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLRRRRRTree : Tree :=
  (Tree.witness (-192 / 149) false)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLRRRRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (529 / 1024), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (529 / 1024), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLRRRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) 2 = (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) 2 = (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (529 / 1024), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLRRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) 1 = (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) 1 = (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLRR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) 0 = (⟨(-23 / 128), (-183 / 1024), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) 0 = (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 4 = (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 4 = (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 3 = (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 3 = (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLRTree : Tree :=
  (Tree.witness (-50000000 / 38852541) false)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (265 / 512), (133 / 256), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (265 / 512), (133 / 256), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 2 = (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 2 = (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (265 / 512), (133 / 256), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLLR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLL_checked : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLL
private def cover7LLRLRRRRLRRRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-16 / 11) false)
        (Tree.witness (-19 / 64) true))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.witness (-16 / 11) false))

private theorem cover7LLRLRRRRLRRRRRLLL : Exterior false false false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (3 / 4), (1), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (3 / 4), (1), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) 2 cover7LLRLRRRRLRRRRRLLLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRRRLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-192 / 131) false)
      (Tree.split
        (Tree.witness (-96 / 65) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-16 / 11) false)
                (Tree.witness (-25 / 32) true))
              (Tree.split
                (Tree.witness (192 / 133) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (16 / 11) false)
                      (Tree.split
                        (Tree.witness (-73 / 96) true)
                        (Tree.witness (96 / 65) false)))
                    (Tree.witness (-16 / 11) false))
                  (Tree.witness (-49 / 64) true))))
            (Tree.split
              (Tree.witness (-3 / 2) false)
              (Tree.split
                (Tree.witness (-3 / 2) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (3 / 32) false)
                        (Tree.witness (16 / 11) false))
                      (Tree.witness (17 / 192) false))
                    (Tree.witness (-192 / 131) false))
                  (Tree.split
                    (Tree.witness (192 / 139) false)
                    (Tree.witness (-25 / 32) true))))))
          (Tree.witness (-16 / 11) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 131) false)
          (Tree.witness (-16 / 11) false))
        (Tree.witness (192 / 131) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 65) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-29 / 96) true)
                    (Tree.witness (-16 / 11) false))
                  (Tree.witness (192 / 133) false)))
              (Tree.witness (64 / 43) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 43) false)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-7 / 24) true)
                    (Tree.witness (-96 / 65) false))))
              (Tree.witness (-61 / 192) true)))
          (Tree.witness (-64 / 43) false))
        (Tree.split
          (Tree.witness (96 / 67) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 65) false)
              (Tree.witness (64 / 43) false))
            (Tree.split
              (Tree.witness (-64 / 43) false)
              (Tree.witness (192 / 133) false)))))))

private theorem cover7LLRLRRRRLRRRRRLLRLL : Exterior false false false (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-5 / 8), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-5 / 8), (1 / 2), (3 / 4)⟩ : Box) 4 cover7LLRLRRRRLRRRRRLLRLLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRRRLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-3 / 2) false)
      (Tree.split
        (Tree.witness (-32 / 21) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (3 / 32) false)
              (Tree.split
                (Tree.witness (-192 / 127) false)
                (Tree.witness (3 / 32) false)))
            (Tree.witness (1 / 12) false))
          (Tree.witness (-64 / 43) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (24 / 17) false)
          (Tree.witness (-3 / 2) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (-192 / 127) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 45) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-192 / 127) false))
                  (Tree.witness (192 / 137) false)))
              (Tree.witness (16 / 11) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (5 / 64) false))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-48 / 31) false)))))

private theorem cover7LLRLRRRRLRRRRRLLRLR : Exterior false false false (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (3 / 4), (7 / 8), (-5 / 8), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (3 / 4), (7 / 8), (-5 / 8), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) 4 cover7LLRLRRRRLRRRRRLLRLRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRRRLLRL : Exterior false false false (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) 3 = (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-5 / 8), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) 3 = (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (3 / 4), (7 / 8), (-5 / 8), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) 3 (hl.symm ▸ cover7LLRLRRRRLRRRRRLLRLL) (hr.symm ▸ cover7LLRLRRRRLRRRRRLLRLR)

private def cover7LLRLRRRRLRRRRRLLRRTree : Tree :=
  (Tree.witness (-64 / 43) false)

private theorem cover7LLRLRRRRLRRRRRLLRR : Exterior false false false (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (7 / 8), (1), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (7 / 8), (1), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) 3 cover7LLRLRRRRLRRRRRLLRRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRRRLLR : Exterior false false false (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) 2 = (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) 2 = (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (7 / 8), (1), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) 2 (hl.symm ▸ cover7LLRLRRRRLRRRRRLLRL) (hr.symm ▸ cover7LLRLRRRRLRRRRRLLRR)


private theorem cover7LLRLRRRRLRRRRRLL : Exterior false false false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 4), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) 1 = (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (3 / 4), (1), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 4), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) 1 = (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) 1 (hl.symm ▸ cover7LLRLRRRRLRRRRRLLL) (hr.symm ▸ cover7LLRLRRRRLRRRRRLLR)

private def cover7LLRLRRRRLRRRRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (3 / 32) false)
            (Tree.split
              (Tree.witness (3 / 32) false)
              (Tree.witness (-16 / 11) false)))
          (Tree.witness (7 / 96) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-5 / 16) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 65) false)
                  (Tree.witness (-1 / 3) true))
                (Tree.witness (-59 / 192) true))))
          (Tree.split
            (Tree.witness (-21 / 64) true)
            (Tree.split
              (Tree.witness (1 / 12) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (5 / 64) false)
                  (Tree.split
                    (Tree.witness (-21 / 64) true)
                    (Tree.witness (7 / 96) false)))
                (Tree.witness (7 / 96) false))))))
      (Tree.witness (1 / 12) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 131) false)
        (Tree.split
          (Tree.witness (-192 / 131) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (1 / 12) false)
                  (Tree.witness (-17 / 48) true))
                (Tree.witness (-31 / 96) true))
              (Tree.witness (-192 / 131) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-16 / 11) false)
                    (Tree.witness (-37 / 48) true))
                  (Tree.split
                    (Tree.witness (-64 / 43) false)
                    (Tree.split
                      (Tree.witness (-21 / 64) true)
                      (Tree.witness (-143 / 192) true))))
                (Tree.witness (1 / 12) false))
              (Tree.witness (-96 / 65) false)))))
      (Tree.split
        (Tree.witness (5 / 64) false)
        (Tree.split
          (Tree.witness (-64 / 43) false)
          (Tree.witness (13 / 192) false)))))

private theorem cover7LLRLRRRRLRRRRRLRL : Exterior false false false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (3 / 4), (1), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (3 / 4), (1), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) 2 cover7LLRLRRRRLRRRRRLRLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRRRLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-73 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (3 / 32) false)
                  (Tree.witness (-16 / 11) false))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-49 / 64) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (19 / 192) false)
                          (Tree.witness (-145 / 192) true))
                        (Tree.witness (-73 / 96) true)))
                    (Tree.witness (17 / 192) false))
                  (Tree.witness (-145 / 192) true)))
              (Tree.witness (1 / 12) false)))
          (Tree.witness (1 / 12) false))
        (Tree.witness (-96 / 65) false))
      (Tree.witness (-73 / 96) true))
    (Tree.witness (-149 / 192) true))

private theorem cover7LLRLRRRRLRRRRRLRRLLL : Exterior false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-5 / 8), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-5 / 8), (1 / 2), (5 / 8)⟩ : Box) 0 cover7LLRLRRRRLRRRRRLRRLLLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRRRLRRLLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-7 / 24) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 131) false)
                (Tree.witness (-59 / 192) true))
              (Tree.witness (-7 / 24) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (16 / 11) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (16 / 11) false)
                  (Tree.witness (1 / 12) false))
                (Tree.witness (96 / 65) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 131) false)
                  (Tree.witness (-143 / 192) true))
                (Tree.witness (192 / 131) false))
              (Tree.split
                (Tree.witness (-64 / 43) false)
                (Tree.witness (96 / 67) false)))))
        (Tree.split
          (Tree.split
            (Tree.witness (17 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 12) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-61 / 192) true)
                    (Tree.split
                      (Tree.witness (-59 / 192) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-3 / 4) true)
                          (Tree.witness (-5 / 16) true))
                        (Tree.witness (-59 / 192) true))))
                  (Tree.witness (1 / 12) false)))
              (Tree.witness (1 / 12) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-143 / 192) true)
                (Tree.witness (192 / 133) false))
              (Tree.witness (1 / 12) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-37 / 48) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (16 / 11) false)
                      (Tree.witness (-3 / 4) true))
                    (Tree.witness (-73 / 96) true))
                  (Tree.witness (-49 / 64) true)))
              (Tree.witness (17 / 192) false)))))
      (Tree.split
        (Tree.witness (96 / 67) false)
        (Tree.split
          (Tree.witness (-31 / 96) true)
          (Tree.split
            (Tree.witness (192 / 131) false)
            (Tree.split
              (Tree.witness (16 / 11) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (16 / 11) false)
                  (Tree.witness (17 / 192) false))
                (Tree.witness (-5 / 16) true)))))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (3 / 32) false)
            (Tree.split
              (Tree.split
                (Tree.witness (17 / 192) false)
                (Tree.split
                  (Tree.witness (-19 / 64) true)
                  (Tree.witness (1 / 12) false)))
              (Tree.witness (1 / 12) false))))
        (Tree.witness (5 / 64) false))
      (Tree.witness (-29 / 96) true)))

private theorem cover7LLRLRRRRLRRRRRLRRLLRLLL : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-1 / 8), (-1 / 16), (3 / 4), (13 / 16), (-3 / 4), (-5 / 8), (5 / 8), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (-1 / 16), (-1 / 8), (-1 / 16), (3 / 4), (13 / 16), (-3 / 4), (-5 / 8), (5 / 8), (3 / 4)⟩ : Box) 3 cover7LLRLRRRRLRRRRRLRRLLRLLLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRRRLRRLLRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-96 / 65) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-145 / 192) true)
              (Tree.split
                (Tree.witness (-192 / 131) false)
                (Tree.witness (-71 / 96) true)))
            (Tree.witness (17 / 192) false))
          (Tree.witness (-16 / 11) false))
        (Tree.witness (-73 / 96) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 127) false)
        (Tree.split
          (Tree.witness (192 / 133) false)
          (Tree.witness (-96 / 65) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-5 / 16) true)
                (Tree.split
                  (Tree.witness (-21 / 64) true)
                  (Tree.split
                    (Tree.witness (-61 / 192) true)
                    (Tree.split
                      (Tree.witness (-143 / 192) true)
                      (Tree.witness (-5 / 16) true)))))
              (Tree.witness (-1 / 3) true))
            (Tree.witness (-61 / 192) true))
          (Tree.witness (-192 / 127) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 67) false)
                (Tree.witness (-145 / 192) true))
              (Tree.witness (16 / 11) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-5 / 16) true)
                    (Tree.witness (-96 / 65) false))
                  (Tree.witness (96 / 67) false))
                (Tree.split
                  (Tree.witness (3 / 32) false)
                  (Tree.witness (-149 / 192) true)))
              (Tree.witness (24 / 17) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-145 / 192) true)
              (Tree.split
                (Tree.witness (-3 / 2) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (96 / 67) false)
                    (Tree.witness (-73 / 96) true))
                  (Tree.witness (-49 / 64) true))))
            (Tree.split
              (Tree.witness (-64 / 43) false)
              (Tree.split
                (Tree.witness (-3 / 2) false)
                (Tree.split
                  (Tree.witness (-192 / 127) false)
                  (Tree.witness (-49 / 64) true)))))))))

private theorem cover7LLRLRRRRLRRRRRLRRLLRLLRL : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-1 / 8), (-1 / 16), (13 / 16), (7 / 8), (-3 / 4), (-11 / 16), (5 / 8), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (-1 / 16), (-1 / 8), (-1 / 16), (13 / 16), (7 / 8), (-3 / 4), (-11 / 16), (5 / 8), (3 / 4)⟩ : Box) 4 cover7LLRLRRRRLRRRRRLRRLLRLLRLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRRRLRRLLRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-96 / 65) false)
      (Tree.witness (17 / 192) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-31 / 96) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 43) false)
              (Tree.witness (-31 / 96) true))
            (Tree.witness (-5 / 16) true))
          (Tree.witness (-96 / 65) false)))
      (Tree.split
        (Tree.witness (-61 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-61 / 192) true)
                  (Tree.split
                    (Tree.witness (-29 / 96) true)
                    (Tree.witness (-64 / 43) false)))
                (Tree.witness (5 / 64) false))
              (Tree.witness (-5 / 16) true))
            (Tree.witness (-59 / 192) true))
          (Tree.witness (-32 / 21) false)))))

private theorem cover7LLRLRRRRLRRRRRLRRLLRLLRR : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-1 / 8), (-1 / 16), (13 / 16), (7 / 8), (-11 / 16), (-5 / 8), (5 / 8), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (-1 / 16), (-1 / 8), (-1 / 16), (13 / 16), (7 / 8), (-11 / 16), (-5 / 8), (5 / 8), (3 / 4)⟩ : Box) 4 cover7LLRLRRRRLRRRRRLRRLLRLLRRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRRRLRRLLRLLR : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-1 / 8), (-1 / 16), (13 / 16), (7 / 8), (-3 / 4), (-5 / 8), (5 / 8), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-1 / 8), (-1 / 16), (13 / 16), (7 / 8), (-3 / 4), (-5 / 8), (5 / 8), (3 / 4)⟩ : Box) 3 = (⟨(-1 / 8), (-1 / 16), (-1 / 8), (-1 / 16), (13 / 16), (7 / 8), (-3 / 4), (-11 / 16), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-1 / 8), (-1 / 16), (13 / 16), (7 / 8), (-3 / 4), (-5 / 8), (5 / 8), (3 / 4)⟩ : Box) 3 = (⟨(-1 / 8), (-1 / 16), (-1 / 8), (-1 / 16), (13 / 16), (7 / 8), (-11 / 16), (-5 / 8), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (-1 / 16), (-1 / 8), (-1 / 16), (13 / 16), (7 / 8), (-3 / 4), (-5 / 8), (5 / 8), (3 / 4)⟩ : Box) 3 (hl.symm ▸ cover7LLRLRRRRLRRRRRLRRLLRLLRL) (hr.symm ▸ cover7LLRLRRRRLRRRRRLRRLLRLLRR)


private theorem cover7LLRLRRRRLRRRRRLRRLLRLL : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-1 / 8), (-1 / 16), (3 / 4), (7 / 8), (-3 / 4), (-5 / 8), (5 / 8), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-1 / 8), (-1 / 16), (3 / 4), (7 / 8), (-3 / 4), (-5 / 8), (5 / 8), (3 / 4)⟩ : Box) 2 = (⟨(-1 / 8), (-1 / 16), (-1 / 8), (-1 / 16), (3 / 4), (13 / 16), (-3 / 4), (-5 / 8), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-1 / 8), (-1 / 16), (3 / 4), (7 / 8), (-3 / 4), (-5 / 8), (5 / 8), (3 / 4)⟩ : Box) 2 = (⟨(-1 / 8), (-1 / 16), (-1 / 8), (-1 / 16), (13 / 16), (7 / 8), (-3 / 4), (-5 / 8), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (-1 / 16), (-1 / 8), (-1 / 16), (3 / 4), (7 / 8), (-3 / 4), (-5 / 8), (5 / 8), (3 / 4)⟩ : Box) 2 (hl.symm ▸ cover7LLRLRRRRLRRRRRLRRLLRLLL) (hr.symm ▸ cover7LLRLRRRRLRRRRRLRRLLRLLR)

private def cover7LLRLRRRRLRRRRRLRRLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (24 / 17) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-73 / 96) true)
                (Tree.split
                  (Tree.witness (-151 / 192) true)
                  (Tree.witness (192 / 53) true)))
              (Tree.witness (-149 / 192) true))
            (Tree.witness (-151 / 192) true)))
        (Tree.witness (192 / 131) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 133) false)
                (Tree.witness (1 / 12) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-145 / 192) true)
                  (Tree.witness (192 / 133) false))
                (Tree.split
                  (Tree.witness (1 / 12) false)
                  (Tree.witness (24 / 17) false))))
            (Tree.witness (32 / 23) false))
          (Tree.split
            (Tree.witness (1 / 12) false)
            (Tree.witness (-19 / 24) true)))
        (Tree.split
          (Tree.witness (16 / 11) false)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 133) false)
              (Tree.split
                (Tree.witness (96 / 67) false)
                (Tree.witness (17 / 192) false)))
            (Tree.witness (192 / 133) false)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-3 / 2) false)
            (Tree.witness (-151 / 192) true))
          (Tree.witness (-151 / 192) true))
        (Tree.split
          (Tree.witness (192 / 133) false)
          (Tree.split
            (Tree.split
              (Tree.witness (24 / 17) false)
              (Tree.witness (-73 / 96) true))
            (Tree.witness (-149 / 192) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-3 / 2) false)
            (Tree.witness (-151 / 192) true))
          (Tree.witness (-19 / 24) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 45) false)
              (Tree.witness (-3 / 2) false))
            (Tree.witness (64 / 45) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-49 / 64) true)
                  (Tree.witness (192 / 133) false))
                (Tree.split
                  (Tree.witness (1 / 12) false)
                  (Tree.witness (192 / 137) false)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-151 / 192) true)
                  (Tree.split
                    (Tree.witness (-32 / 21) false)
                    (Tree.witness (-25 / 32) true)))
                (Tree.split
                  (Tree.witness (-151 / 192) true)
                  (Tree.split
                    (Tree.witness (-192 / 127) false)
                    (Tree.witness (-25 / 32) true)))))
            (Tree.witness (-37 / 48) true))))))

private theorem cover7LLRLRRRRLRRRRRLRRLLRLR : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-1 / 16), (0), (3 / 4), (7 / 8), (-3 / 4), (-5 / 8), (5 / 8), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (-1 / 16), (-1 / 16), (0), (3 / 4), (7 / 8), (-3 / 4), (-5 / 8), (5 / 8), (3 / 4)⟩ : Box) 2 cover7LLRLRRRRLRRRRRLRRLLRLRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRRRLRRLLRL : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-5 / 8), (5 / 8), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-5 / 8), (5 / 8), (3 / 4)⟩ : Box) 1 = (⟨(-1 / 8), (-1 / 16), (-1 / 8), (-1 / 16), (3 / 4), (7 / 8), (-3 / 4), (-5 / 8), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-5 / 8), (5 / 8), (3 / 4)⟩ : Box) 1 = (⟨(-1 / 8), (-1 / 16), (-1 / 16), (0), (3 / 4), (7 / 8), (-3 / 4), (-5 / 8), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (-1 / 16), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-5 / 8), (5 / 8), (3 / 4)⟩ : Box) 1 (hl.symm ▸ cover7LLRLRRRRLRRRRRLRRLLRLL) (hr.symm ▸ cover7LLRLRRRRLRRRRRLRRLLRLR)

private def cover7LLRLRRRRLRRRRRLRRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (5 / 64) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-59 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (1 / 12) false)
                    (Tree.witness (96 / 65) false))
                  (Tree.witness (5 / 64) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-145 / 192) true)
                    (Tree.witness (96 / 67) false))
                  (Tree.witness (1 / 12) false))))
            (Tree.witness (7 / 96) false)))
        (Tree.witness (7 / 96) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-49 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (17 / 192) false)
                    (Tree.witness (-31 / 96) true))
                  (Tree.witness (-29 / 96) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-73 / 96) true)
                    (Tree.split
                      (Tree.witness (-5 / 16) true)
                      (Tree.witness (-3 / 4) true)))
                  (Tree.split
                    (Tree.witness (-145 / 192) true)
                    (Tree.witness (-31 / 96) true))))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-149 / 192) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-5 / 16) true)
                          (Tree.witness (-73 / 96) true))
                        (Tree.witness (-37 / 48) true))
                      (Tree.witness (-37 / 48) true)))
                  (Tree.split
                    (Tree.witness (-149 / 192) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-61 / 192) true)
                        (Tree.witness (-49 / 64) true))
                      (Tree.witness (-37 / 48) true))))
                (Tree.witness (-37 / 48) true)))
            (Tree.split
              (Tree.witness (5 / 64) false)
              (Tree.witness (-151 / 192) true))))
        (Tree.witness (1 / 12) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-19 / 24) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 9) true)
                (Tree.witness (-73 / 96) true))
              (Tree.witness (-25 / 32) true))
            (Tree.witness (-151 / 192) true)))
        (Tree.split
          (Tree.witness (-51 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (5 / 64) false)
              (Tree.witness (-25 / 32) true))
            (Tree.witness (-19 / 24) true))))
      (Tree.witness (-25 / 32) true)))

private theorem cover7LLRLRRRRLRRRRRLRRLLRR : Exterior false false false (⟨(-1 / 16), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-5 / 8), (5 / 8), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 16), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-5 / 8), (5 / 8), (3 / 4)⟩ : Box) 1 cover7LLRLRRRRLRRRRRLRRLLRRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRRRLRRLLR : Exterior false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-5 / 8), (5 / 8), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-5 / 8), (5 / 8), (3 / 4)⟩ : Box) 0 = (⟨(-1 / 8), (-1 / 16), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-5 / 8), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-5 / 8), (5 / 8), (3 / 4)⟩ : Box) 0 = (⟨(-1 / 16), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-5 / 8), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-5 / 8), (5 / 8), (3 / 4)⟩ : Box) 0 (hl.symm ▸ cover7LLRLRRRRLRRRRRLRRLLRL) (hr.symm ▸ cover7LLRLRRRRLRRRRRLRRLLRR)


private theorem cover7LLRLRRRRLRRRRRLRRLL : Exterior false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-5 / 8), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-5 / 8), (1 / 2), (3 / 4)⟩ : Box) 4 = (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-5 / 8), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-5 / 8), (1 / 2), (3 / 4)⟩ : Box) 4 = (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-5 / 8), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-5 / 8), (1 / 2), (3 / 4)⟩ : Box) 4 (hl.symm ▸ cover7LLRLRRRRLRRRRRLRRLLL) (hr.symm ▸ cover7LLRLRRRRLRRRRRLRRLLR)

private def cover7LLRLRRRRLRRRRRLRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (1 / 12) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-19 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (5 / 64) false)
              (Tree.witness (-59 / 192) true))
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (17 / 192) false)
              (Tree.split
                (Tree.witness (32 / 23) false)
                (Tree.witness (5 / 64) false)))
            (Tree.witness (7 / 96) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 125) false)
                (Tree.witness (-151 / 192) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-32 / 21) false)
                        (Tree.witness (-5 / 16) true))
                      (Tree.witness (-59 / 192) true))
                    (Tree.witness (-3 / 2) false))
                  (Tree.split
                    (Tree.witness (192 / 137) false)
                    (Tree.witness (-32 / 21) false)))
                (Tree.split
                  (Tree.witness (1 / 12) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-51 / 64) true)
                        (Tree.witness (64 / 45) false))
                      (Tree.witness (7 / 96) false))
                    (Tree.witness (-19 / 24) true)))))
            (Tree.witness (1 / 12) false))))
      (Tree.witness (13 / 192) false)))

private theorem cover7LLRLRRRRLRRRRRLRRLR : Exterior false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-5 / 8), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-5 / 8), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) 4 cover7LLRLRRRRLRRRRRLRRLRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRRRLRRL : Exterior false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) 3 = (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-5 / 8), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) 3 = (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-5 / 8), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) 3 (hl.symm ▸ cover7LLRLRRRRLRRRRRLRRLL) (hr.symm ▸ cover7LLRLRRRRLRRRRRLRRLR)

private def cover7LLRLRRRRLRRRRRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-37 / 48) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 43) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-151 / 192) true)
                (Tree.split
                  (Tree.witness (-64 / 43) false)
                  (Tree.witness (-25 / 32) true)))
              (Tree.witness (-32 / 21) false))
            (Tree.witness (-37 / 48) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-151 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-3 / 4) true)
                        (Tree.witness (-192 / 127) false))
                      (Tree.witness (-37 / 48) true))
                    (Tree.witness (-25 / 32) true))
                  (Tree.witness (-25 / 32) true)))
              (Tree.split
                (Tree.witness (-19 / 24) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-3 / 2) false)
                    (Tree.witness (-25 / 32) true))
                  (Tree.witness (-151 / 192) true))))
            (Tree.witness (-25 / 32) true))
          (Tree.witness (-77 / 96) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (-64 / 43) false)
        (Tree.witness (-13 / 16) true))
      (Tree.split
        (Tree.witness (-192 / 125) false)
        (Tree.split
          (Tree.witness (5 / 64) false)
          (Tree.witness (-77 / 96) true)))))

private theorem cover7LLRLRRRRLRRRRRLRRR : Exterior false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (7 / 8), (1), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (7 / 8), (1), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) 3 cover7LLRLRRRRLRRRRRLRRRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRRRLRR : Exterior false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) 2 = (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) 2 = (⟨(-1 / 8), (0), (-1 / 8), (0), (7 / 8), (1), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) 2 (hl.symm ▸ cover7LLRLRRRRLRRRRRLRRL) (hr.symm ▸ cover7LLRLRRRRLRRRRRLRRR)


private theorem cover7LLRLRRRRLRRRRRLR : Exterior false false false (⟨(-1 / 8), (0), (-1 / 4), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 4), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) 1 = (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (3 / 4), (1), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 4), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) 1 = (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (0), (-1 / 4), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) 1 (hl.symm ▸ cover7LLRLRRRRLRRRRRLRL) (hr.symm ▸ cover7LLRLRRRRLRRRRRLRR)


private theorem cover7LLRLRRRRLRRRRRL : Exterior false false false (⟨(-1 / 4), (0), (-1 / 4), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1 / 4), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) 0 = (⟨(-1 / 4), (-1 / 8), (-1 / 4), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1 / 4), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) 0 = (⟨(-1 / 8), (0), (-1 / 4), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 4), (0), (-1 / 4), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) 0 (hl.symm ▸ cover7LLRLRRRRLRRRRRLL) (hr.symm ▸ cover7LLRLRRRRLRRRRRLR)

public theorem cover7LLRLRRRRLRRRRRL_checked : Exterior false false false (⟨(-1 / 4), (0), (-1 / 4), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) := cover7LLRLRRRRLRRRRRL

end CFM.Six.PhaseCover
