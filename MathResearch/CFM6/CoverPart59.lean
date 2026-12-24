module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover2RRLLLLLLRRRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-41 / 96) true)
        (Tree.witness (-41 / 96) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-89 / 192) true)
            (Tree.split
              (Tree.witness (-91 / 192) true)
              (Tree.split
                (Tree.witness (-7 / 16) true)
                (Tree.split
                  (Tree.witness (-91 / 192) true)
                  (Tree.split
                    (Tree.witness (-55 / 64) true)
                    (Tree.witness (-1 / 2) true))))))
          (Tree.witness (-17 / 32) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-29 / 64) true)
            (Tree.split
              (Tree.witness (-11 / 24) true)
              (Tree.split
                (Tree.witness (-41 / 96) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1 / 96) false)
                    (Tree.witness (-23 / 48) true))
                  (Tree.witness (-1 / 64) false)))))
          (Tree.witness (-47 / 96) true))))
    (Tree.split
      (Tree.witness (48 / 37) false)
      (Tree.split
        (Tree.witness (48 / 37) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 151) false)
                (Tree.split
                  (Tree.witness (192 / 151) false)
                  (Tree.split
                    (Tree.witness (-173 / 192) true)
                    (Tree.witness (-29 / 64) true))))
              (Tree.witness (24 / 19) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 49) false)
                  (Tree.witness (-1 / 96) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-179 / 192) true)
                    (Tree.witness (64 / 49) false))
                  (Tree.witness (0) false)))
              (Tree.witness (-59 / 64) true)))
          (Tree.witness (48 / 37) false)))))

private theorem cover2RRLLLLLLRRRLLLLL : Exterior true false true (⟨(1 / 4), (3 / 8), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (3 / 8), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) 1 cover2RRLLLLLLRRRLLLLLTree (by decide +kernel)

private def cover2RRLLLLLLRRRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-85 / 192) true)
              (Tree.witness (192 / 143) false))
            (Tree.witness (-1 / 96) false))
          (Tree.witness (-11 / 24) true))
        (Tree.split
          (Tree.witness (-1 / 48) false)
          (Tree.witness (-85 / 192) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-29 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 143) false)
                  (Tree.split
                    (Tree.witness (-7 / 8) true)
                    (Tree.witness (-11 / 24) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-85 / 96) true)
                    (Tree.witness (-25 / 48) true))
                  (Tree.split
                    (Tree.witness (-173 / 192) true)
                    (Tree.witness (-15 / 32) true)))))
            (Tree.witness (96 / 5) false))
          (Tree.witness (-31 / 64) true))
        (Tree.split
          (Tree.witness (-1 / 48) false)
          (Tree.witness (-29 / 64) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (64 / 47) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1 / 64) false)
              (Tree.witness (-181 / 192) true))
            (Tree.witness (-5 / 192) false))
          (Tree.witness (192 / 143) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (-163 / 192) true)
          (Tree.witness (96 / 71) false))
        (Tree.split
          (Tree.witness (-43 / 48) true)
          (Tree.witness (192 / 151) false)))))

private theorem cover2RRLLLLLLRRRLLLLR : Exterior true false true (⟨(3 / 8), (1 / 2), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound true false true (⟨(3 / 8), (1 / 2), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) 1 cover2RRLLLLLLRRRLLLLRTree (by decide +kernel)


private theorem cover2RRLLLLLLRRRLLLL : Exterior true false true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) 0 = (⟨(1 / 4), (3 / 8), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) 0 = (⟨(3 / 8), (1 / 2), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) 0 (hl.symm ▸ cover2RRLLLLLLRRRLLLLL) (hr.symm ▸ cover2RRLLLLLLRRRLLLLR)

private def cover2RRLLLLLLRRRLLLRTree : Tree :=
  (Tree.witness (24 / 19) false)

private theorem cover2RRLLLLLLRRRLLLR : Exterior true false true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1 / 4), (0)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1 / 4), (0)⟩ : Box) 0 cover2RRLLLLLLRRRLLLRTree (by decide +kernel)


private theorem cover2RRLLLLLLRRRLLL : Exterior true false true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (0)⟩ : Box) 4 = (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (0)⟩ : Box) 4 = (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (0)⟩ : Box) 4 (hl.symm ▸ cover2RRLLLLLLRRRLLLL) (hr.symm ▸ cover2RRLLLLLLRRRLLLR)

private def cover2RRLLLLLLRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-83 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-27 / 64) true)
                  (Tree.witness (16 / 13) false))
                (Tree.witness (-1 / 48) false))
              (Tree.witness (32 / 25) false))
            (Tree.witness (-73 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (0) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (64 / 51) false)
                      (Tree.witness (-1 / 48) false))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-187 / 192) true)
                        (Tree.witness (192 / 151) false))
                      (Tree.witness (-1 / 48) false))))
                (Tree.witness (-1 / 48) false))
              (Tree.split
                (Tree.witness (-43 / 96) true)
                (Tree.split
                  (Tree.witness (-89 / 192) true)
                  (Tree.witness (192 / 155) false))))
            (Tree.split
              (Tree.witness (-7 / 192) false)
              (Tree.witness (-85 / 192) true)))))
      (Tree.split
        (Tree.witness (-1 / 48) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-7 / 192) false)
              (Tree.witness (192 / 157) false))
            (Tree.witness (-1 / 24) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-91 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-7 / 16) true)
                  (Tree.split
                    (Tree.witness (24 / 19) false)
                    (Tree.split
                      (Tree.witness (192 / 151) false)
                      (Tree.witness (-7 / 192) false))))
                (Tree.witness (-7 / 192) false)))
            (Tree.witness (-3 / 64) false)))))
    (Tree.split
      (Tree.witness (-91 / 192) true)
      (Tree.split
        (Tree.witness (-31 / 64) true)
        (Tree.split
          (Tree.witness (96 / 79) false)
          (Tree.witness (-43 / 96) true)))))

private theorem cover2RRLLLLLLRRRLLR : Exterior true false true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) 4 cover2RRLLLLLLRRRLLRTree (by decide +kernel)


private theorem cover2RRLLLLLLRRRLL : Exterior true false true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 3 = (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 3 = (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 3 (hl.symm ▸ cover2RRLLLLLLRRRLLL) (hr.symm ▸ cover2RRLLLLLLRRRLLR)

private def cover2RRLLLLLLRRRLRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-23 / 48) true)
          (Tree.split
            (Tree.witness (-95 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-19 / 24) true)
                (Tree.split
                  (Tree.witness (-57 / 64) true)
                  (Tree.witness (-25 / 48) true)))
              (Tree.witness (-55 / 64) true))))
        (Tree.witness (-7 / 12) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-85 / 192) true)
          (Tree.split
            (Tree.witness (-11 / 24) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-29 / 32) true)
                  (Tree.witness (-31 / 64) true))
                (Tree.witness (-1 / 96) false))
              (Tree.split
                (Tree.witness (-7 / 8) true)
                (Tree.split
                  (Tree.witness (-15 / 16) true)
                  (Tree.witness (-91 / 192) true))))))
        (Tree.witness (-97 / 192) true)))
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-15 / 32) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-83 / 96) true)
                (Tree.split
                  (Tree.witness (-59 / 64) true)
                  (Tree.witness (-95 / 192) true)))
              (Tree.witness (-173 / 192) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-43 / 96) true)
              (Tree.witness (-57 / 64) true))
            (Tree.witness (-29 / 32) true)))
        (Tree.witness (-101 / 192) true))))

private theorem cover2RRLLLLLLRRRLRLLLL : Exterior true false true (⟨(1 / 4), (3 / 8), (0), (1 / 8), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (3 / 8), (0), (1 / 8), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) 2 cover2RRLLLLLLRRRLRLLLLTree (by decide +kernel)

private def cover2RRLLLLLLRRRLRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-5 / 6) true)
                (Tree.split
                  (Tree.witness (-173 / 192) true)
                  (Tree.witness (-95 / 192) true)))
              (Tree.witness (-167 / 192) true))
            (Tree.witness (-85 / 96) true))
          (Tree.witness (-169 / 192) true))
        (Tree.witness (192 / 149) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-11 / 12) true)
                  (Tree.witness (-89 / 192) true))
                (Tree.split
                  (Tree.witness (-89 / 96) true)
                  (Tree.witness (-29 / 64) true)))
              (Tree.witness (-57 / 64) true))
            (Tree.witness (-11 / 12) true))
          (Tree.witness (-29 / 32) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-95 / 192) true)
            (Tree.witness (192 / 151) false))
          (Tree.split
            (Tree.witness (-23 / 48) true)
            (Tree.witness (16 / 13) false)))))
    (Tree.split
      (Tree.witness (-49 / 64) true)
      (Tree.split
        (Tree.witness (-11 / 12) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-49 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 51) false)
                (Tree.split
                  (Tree.witness (-89 / 96) true)
                  (Tree.witness (-101 / 192) true)))
              (Tree.witness (-43 / 48) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-31 / 64) true)
              (Tree.witness (-57 / 64) true))
            (Tree.witness (-173 / 192) true))))))

private theorem cover2RRLLLLLLRRRLRLLLR : Exterior true false true (⟨(1 / 4), (3 / 8), (1 / 8), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (3 / 8), (1 / 8), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) 2 cover2RRLLLLLLRRRLRLLLRTree (by decide +kernel)


private theorem cover2RRLLLLLLRRRLRLLL : Exterior true false true (⟨(1 / 4), (3 / 8), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (3 / 8), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) 1 = (⟨(1 / 4), (3 / 8), (0), (1 / 8), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (3 / 8), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) 1 = (⟨(1 / 4), (3 / 8), (1 / 8), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 4), (3 / 8), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) 1 (hl.symm ▸ cover2RRLLLLLLRRRLRLLLL) (hr.symm ▸ cover2RRLLLLLLRRRLRLLLR)

private def cover2RRLLLLLLRRRLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (16) false)
              (Tree.witness (-55 / 64) true))
            (Tree.witness (64 / 3) false))
          (Tree.witness (-101 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1 / 192) false)
              (Tree.split
                (Tree.witness (-1 / 64) false)
                (Tree.witness (-11 / 12) true)))
            (Tree.witness (-7 / 192) false))
          (Tree.split
            (Tree.witness (-47 / 96) true)
            (Tree.witness (64 / 5) false))))
      (Tree.split
        (Tree.witness (-139 / 192) true)
        (Tree.split
          (Tree.witness (-57 / 64) true)
          (Tree.split
            (Tree.witness (-1 / 2) true)
            (Tree.witness (192 / 13) false)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-29 / 32) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-49 / 96) true)
              (Tree.witness (64 / 49) false))
            (Tree.witness (16) false)))
        (Tree.split
          (Tree.witness (-181 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 25) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-89 / 192) true)
                      (Tree.witness (-59 / 64) true))
                    (Tree.witness (-1 / 2) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-11 / 12) true)
                    (Tree.witness (-9 / 16) true))
                  (Tree.split
                    (Tree.witness (-179 / 192) true)
                    (Tree.witness (-33 / 64) true))))
              (Tree.split
                (Tree.witness (192 / 151) false)
                (Tree.witness (-29 / 32) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 13) false)
                  (Tree.split
                    (Tree.witness (-181 / 192) true)
                    (Tree.witness (-15 / 32) true)))
                (Tree.witness (96 / 7) false))
              (Tree.witness (-175 / 192) true)))))
      (Tree.witness (-167 / 192) true)))

private theorem cover2RRLLLLLLRRRLRLLR : Exterior true false true (⟨(3 / 8), (1 / 2), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound true false true (⟨(3 / 8), (1 / 2), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) 1 cover2RRLLLLLLRRRLRLLRTree (by decide +kernel)


private theorem cover2RRLLLLLLRRRLRLL : Exterior true false true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) 0 = (⟨(1 / 4), (3 / 8), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) 0 = (⟨(3 / 8), (1 / 2), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) 0 (hl.symm ▸ cover2RRLLLLLLRRRLRLLL) (hr.symm ▸ cover2RRLLLLLLRRRLRLLR)

private def cover2RRLLLLLLRRRLRLRTree : Tree :=
  (Tree.witness (-31 / 64) true)

private theorem cover2RRLLLLLLRRRLRLR : Exterior true false true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 4), (0)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 4), (0)⟩ : Box) 0 cover2RRLLLLLLRRRLRLRTree (by decide +kernel)


private theorem cover2RRLLLLLLRRRLRL : Exterior true false true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (0)⟩ : Box) 4 = (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (0)⟩ : Box) 4 = (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (0)⟩ : Box) 4 (hl.symm ▸ cover2RRLLLLLLRRRLRLL) (hr.symm ▸ cover2RRLLLLLLRRRLRLR)

private def cover2RRLLLLLLRRRLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-43 / 96) true)
          (Tree.witness (-5 / 192) false))
        (Tree.witness (-47 / 96) true))
      (Tree.witness (-7 / 16) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-11 / 24) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-179 / 192) true)
                  (Tree.witness (-23 / 48) true))
                (Tree.witness (-7 / 16) true))
              (Tree.split
                (Tree.witness (-11 / 12) true)
                (Tree.split
                  (Tree.witness (-23 / 24) true)
                  (Tree.witness (-91 / 192) true)))))
          (Tree.split
            (Tree.split
              (Tree.witness (-43 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-181 / 192) true)
                  (Tree.witness (-47 / 96) true))
                (Tree.witness (-41 / 96) true)))
            (Tree.witness (-89 / 96) true)))
        (Tree.witness (-95 / 192) true))
      (Tree.split
        (Tree.witness (-1 / 32) false)
        (Tree.witness (-47 / 96) true))))

private theorem cover2RRLLLLLLRRRLRRLLL : Exterior true false true (⟨(1 / 4), (3 / 8), (0), (1 / 8), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (3 / 8), (0), (1 / 8), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) 2 cover2RRLLLLLLRRRLRRLLLTree (by decide +kernel)

private def cover2RRLLLLLLRRRLRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-15 / 16) true)
                (Tree.witness (-29 / 64) true))
              (Tree.witness (-79 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-23 / 24) true)
                (Tree.witness (-85 / 192) true))
              (Tree.witness (-1 / 48) false)))
          (Tree.witness (-91 / 96) true))
        (Tree.witness (-15 / 16) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-23 / 48) true)
          (Tree.split
            (Tree.witness (-43 / 96) true)
            (Tree.split
              (Tree.witness (96 / 79) false)
              (Tree.witness (-43 / 96) true))))
        (Tree.split
          (Tree.witness (-15 / 32) true)
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 77) false)
              (Tree.split
                (Tree.witness (-61 / 64) true)
                (Tree.witness (-91 / 192) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-23 / 24) true)
                (Tree.witness (-23 / 48) true))
              (Tree.split
                (Tree.witness (-47 / 48) true)
                (Tree.witness (-91 / 192) true)))))))
    (Tree.split
      (Tree.witness (-7 / 192) false)
      (Tree.split
        (Tree.witness (-29 / 64) true)
        (Tree.witness (-1 / 32) false))))

private theorem cover2RRLLLLLLRRRLRRLLRL : Exterior true false true (⟨(1 / 4), (3 / 8), (1 / 8), (1 / 4), (-3 / 4), (-5 / 8), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (3 / 8), (1 / 8), (1 / 4), (-3 / 4), (-5 / 8), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) 3 cover2RRLLLLLLRRRLRRLLRLTree (by decide +kernel)

private def cover2RRLLLLLLRRRLRRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-15 / 16) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-23 / 48) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-15 / 16) true)
                (Tree.witness (-1 / 2) true))
              (Tree.split
                (Tree.witness (-91 / 96) true)
                (Tree.witness (-47 / 96) true)))
            (Tree.split
              (Tree.witness (-173 / 192) true)
              (Tree.split
                (Tree.witness (-187 / 192) true)
                (Tree.witness (-47 / 96) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (-11 / 24) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-23 / 24) true)
                (Tree.witness (-101 / 192) true))
              (Tree.split
                (Tree.witness (-31 / 32) true)
                (Tree.witness (-49 / 96) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-59 / 64) true)
              (Tree.split
                (Tree.witness (-191 / 192) true)
                (Tree.witness (-15 / 32) true)))
            (Tree.witness (-23 / 24) true)))))
    (Tree.split
      (Tree.witness (-1 / 48) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-23 / 48) true)
          (Tree.split
            (Tree.witness (-85 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-63 / 64) true)
                (Tree.witness (-47 / 96) true))
              (Tree.witness (-43 / 96) true))))
        (Tree.split
          (Tree.witness (-29 / 64) true)
          (Tree.split
            (Tree.witness (-1 / 48) false)
            (Tree.witness (-63 / 64) true))))))

private theorem cover2RRLLLLLLRRRLRRLLRR : Exterior true false true (⟨(1 / 4), (3 / 8), (1 / 8), (1 / 4), (-5 / 8), (-1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (3 / 8), (1 / 8), (1 / 4), (-5 / 8), (-1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) 3 cover2RRLLLLLLRRRLRRLLRRTree (by decide +kernel)


private theorem cover2RRLLLLLLRRRLRRLLR : Exterior true false true (⟨(1 / 4), (3 / 8), (1 / 8), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (3 / 8), (1 / 8), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) 2 = (⟨(1 / 4), (3 / 8), (1 / 8), (1 / 4), (-3 / 4), (-5 / 8), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (3 / 8), (1 / 8), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) 2 = (⟨(1 / 4), (3 / 8), (1 / 8), (1 / 4), (-5 / 8), (-1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 4), (3 / 8), (1 / 8), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) 2 (hl.symm ▸ cover2RRLLLLLLRRRLRRLLRL) (hr.symm ▸ cover2RRLLLLLLRRRLRRLLRR)


private theorem cover2RRLLLLLLRRRLRRLL : Exterior true false true (⟨(1 / 4), (3 / 8), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (3 / 8), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) 1 = (⟨(1 / 4), (3 / 8), (0), (1 / 8), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (3 / 8), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) 1 = (⟨(1 / 4), (3 / 8), (1 / 8), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 4), (3 / 8), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) 1 (hl.symm ▸ cover2RRLLLLLLRRRLRRLLL) (hr.symm ▸ cover2RRLLLLLLRRRLRRLLR)

private def cover2RRLLLLLLRRRLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1 / 24) false)
          (Tree.split
            (Tree.witness (-23 / 48) true)
            (Tree.witness (-7 / 192) false)))
        (Tree.witness (-3 / 64) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-1 / 32) false)
          (Tree.split
            (Tree.witness (-15 / 32) true)
            (Tree.split
              (Tree.witness (-23 / 48) true)
              (Tree.split
                (Tree.witness (-7 / 192) false)
                (Tree.split
                  (Tree.witness (-11 / 12) true)
                  (Tree.witness (-5 / 96) false))))))
        (Tree.witness (-1 / 24) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-187 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-7 / 192) false)
                    (Tree.witness (-47 / 96) true))
                  (Tree.witness (-85 / 192) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-91 / 96) true)
                    (Tree.witness (-95 / 192) true))
                  (Tree.witness (-1 / 24) false)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-63 / 64) true)
                    (Tree.witness (192 / 151) false))
                  (Tree.witness (-7 / 192) false))
                (Tree.witness (-181 / 192) true)))
            (Tree.witness (-7 / 192) false)))
        (Tree.witness (-5 / 96) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-191 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-31 / 32) true)
                    (Tree.witness (-1 / 2) true))
                  (Tree.witness (-7 / 192) false))
                (Tree.witness (-181 / 192) true))
              (Tree.witness (-31 / 32) true))
            (Tree.witness (-91 / 96) true)))
        (Tree.witness (-3 / 64) false))))

private theorem cover2RRLLLLLLRRRLRRLR : Exterior true false true (⟨(3 / 8), (1 / 2), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound true false true (⟨(3 / 8), (1 / 2), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) 1 cover2RRLLLLLLRRRLRRLRTree (by decide +kernel)


private theorem cover2RRLLLLLLRRRLRRL : Exterior true false true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) 0 = (⟨(1 / 4), (3 / 8), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) 0 = (⟨(3 / 8), (1 / 2), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) 0 (hl.symm ▸ cover2RRLLLLLLRRRLRRLL) (hr.symm ▸ cover2RRLLLLLLRRRLRRLR)

private def cover2RRLLLLLLRRRLRRRTree : Tree :=
  (Tree.split
    (Tree.witness (-95 / 192) true)
    (Tree.split
      (Tree.witness (-97 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-47 / 96) true)
              (Tree.split
                (Tree.witness (-95 / 192) true)
                (Tree.witness (6 / 5) false)))
            (Tree.witness (-13 / 24) true))
          (Tree.witness (-15 / 32) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1 / 2) true)
              (Tree.split
                (Tree.witness (-49 / 96) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-181 / 192) true)
                      (Tree.witness (-53 / 96) true))
                    (Tree.split
                      (Tree.witness (-185 / 192) true)
                      (Tree.witness (-101 / 192) true)))
                  (Tree.split
                    (Tree.witness (192 / 19) false)
                    (Tree.split
                      (Tree.witness (-95 / 96) true)
                      (Tree.witness (-103 / 192) true))))))
            (Tree.witness (-109 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-47 / 96) true)
              (Tree.split
                (Tree.witness (-1 / 2) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-63 / 64) true)
                      (Tree.witness (-49 / 96) true))
                    (Tree.witness (-15 / 32) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1) true)
                      (Tree.witness (-25 / 48) true))
                    (Tree.witness (-1 / 16) false)))))
            (Tree.witness (-103 / 192) true))))))

private theorem cover2RRLLLLLLRRRLRRR : Exterior true false true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 4), (0)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 4), (0)⟩ : Box) 0 cover2RRLLLLLLRRRLRRRTree (by decide +kernel)


private theorem cover2RRLLLLLLRRRLRR : Exterior true false true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) 4 = (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) 4 = (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) 4 (hl.symm ▸ cover2RRLLLLLLRRRLRRL) (hr.symm ▸ cover2RRLLLLLLRRRLRRR)


private theorem cover2RRLLLLLLRRRLR : Exterior true false true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 3 = (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 3 = (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 3 (hl.symm ▸ cover2RRLLLLLLRRRLRL) (hr.symm ▸ cover2RRLLLLLLRRRLRR)


private theorem cover2RRLLLLLLRRRL : Exterior true false true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 = (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 = (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 (hl.symm ▸ cover2RRLLLLLLRRRLL) (hr.symm ▸ cover2RRLLLLLLRRRLR)

private def cover2RRLLLLLLRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (24 / 19) false)
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 145) false)
            (Tree.split
              (Tree.witness (4 / 3) false)
              (Tree.split
                (Tree.witness (-191 / 192) true)
                (Tree.witness (96 / 73) false))))
          (Tree.witness (192 / 151) false)))
      (Tree.witness (192 / 143) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 155) false)
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (16 / 13) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (-187 / 192) true)
                (Tree.witness (24 / 19) false))
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.split
                  (Tree.witness (192 / 163) false)
                  (Tree.split
                    (Tree.witness (-5 / 192) false)
                    (Tree.witness (-1) true))))))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 71) true)
              (Tree.witness (-1) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (192 / 71) true))
              (Tree.witness (-1) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (48 / 37) false))
              (Tree.witness (-1) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (16 / 13) false))
              (Tree.witness (-1) true)))
          (Tree.witness (-1) true)))
      (Tree.witness (192 / 157) false)))

private theorem cover2RRLLLLLLRRRRL : Exterior true false true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1), (-3 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1), (-3 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 3 cover2RRLLLLLLRRRRLTree (by decide +kernel)

private def cover2RRLLLLLLRRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-11 / 12) true)
              (Tree.witness (4 / 3) false))
            (Tree.split
              (Tree.witness (-61 / 64) true)
              (Tree.witness (192 / 151) false)))
          (Tree.witness (-169 / 192) true))
        (Tree.witness (-7 / 8) true))
      (Tree.witness (-57 / 64) true))
    (Tree.witness (96 / 79) false))

private theorem cover2RRLLLLLLRRRRRL : Exterior true false true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (0)⟩ : Box) 4 cover2RRLLLLLLRRRRRLTree (by decide +kernel)

private def cover2RRLLLLLLRRRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-95 / 96) true)
            (Tree.split
              (Tree.witness (6 / 5) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 157) false)
                  (Tree.witness (-23 / 24) true))
                (Tree.witness (-95 / 96) true))))
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (6 / 5) false)
                    (Tree.witness (-7 / 16) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-191 / 192) true)
                      (Tree.witness (-29 / 64) true))
                    (Tree.witness (-41 / 96) true)))
                (Tree.split
                  (Tree.witness (64 / 55) false)
                  (Tree.witness (-191 / 192) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-1 / 48) false)
                  (Tree.witness (-191 / 192) true))
                (Tree.witness (-1) true)))))
        (Tree.split
          (Tree.witness (-89 / 96) true)
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1) true)
                      (Tree.split
                        (Tree.witness (-11 / 24) true)
                        (Tree.witness (-95 / 96) true)))
                    (Tree.split
                      (Tree.witness (-1) true)
                      (Tree.witness (-11 / 24) true)))
                  (Tree.witness (-95 / 96) true))
                (Tree.witness (-1) true))
              (Tree.witness (-1) true)))))
      (Tree.witness (-63 / 64) true))
    (Tree.witness (-63 / 64) true))

private theorem cover2RRLLLLLLRRRRRRL : Exterior true false true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) 0 cover2RRLLLLLLRRRRRRLTree (by decide +kernel)

private def cover2RRLLLLLLRRRRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192 / 163) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 53) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-23 / 48) true)
                (Tree.split
                  (Tree.witness (192 / 157) false)
                  (Tree.split
                    (Tree.witness (-185 / 192) true)
                    (Tree.witness (-103 / 192) true))))
              (Tree.witness (64 / 53) false)))
          (Tree.witness (-13 / 24) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-47 / 96) true)
              (Tree.witness (96 / 85) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-23 / 48) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-47 / 48) true)
                    (Tree.witness (-25 / 48) true))
                  (Tree.witness (-91 / 192) true)))
              (Tree.split
                (Tree.witness (64 / 55) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (64 / 53) false))
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (-91 / 192) true))))))
          (Tree.witness (-25 / 48) true))))
    (Tree.split
      (Tree.witness (192 / 157) false)
      (Tree.split
        (Tree.witness (192 / 157) false)
        (Tree.split
          (Tree.split
            (Tree.witness (48 / 41) false)
            (Tree.witness (-95 / 96) true))
          (Tree.witness (96 / 79) false)))))

private theorem cover2RRLLLLLLRRRRRRRL : Exterior true false true (⟨(1 / 4), (3 / 8), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 4), (0)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (3 / 8), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 4), (0)⟩ : Box) 1 cover2RRLLLLLLRRRRRRRLTree (by decide +kernel)

private def cover2RRLLLLLLRRRRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 155) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (6 / 5) false)
                (Tree.split
                  (Tree.witness (64 / 53) false)
                  (Tree.witness (-11 / 24) true)))
              (Tree.witness (32 / 27) false))
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 41) false)
                (Tree.split
                  (Tree.witness (32 / 27) false)
                  (Tree.witness (-11 / 192) false)))
              (Tree.witness (-1) true)))
          (Tree.witness (192 / 157) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 53) false)
                (Tree.split
                  (Tree.witness (-59 / 64) true)
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (-25 / 48) true))))
              (Tree.witness (-181 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-11 / 12) true)
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (192 / 155) false)))
                (Tree.witness (-31 / 32) true))
              (Tree.witness (-95 / 96) true)))
          (Tree.witness (192 / 157) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (-1 / 2) true))
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (-1 / 2) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (-97 / 192) true))
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (-97 / 192) true))))
              (Tree.witness (-95 / 96) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (192 / 161) false))
                  (Tree.witness (-1 / 16) false))
                (Tree.witness (-1) true))
              (Tree.witness (-1) true)))
          (Tree.split
            (Tree.witness (-97 / 192) true)
            (Tree.split
              (Tree.witness (-33 / 64) true)
              (Tree.witness (192 / 163) false))))))
    (Tree.split
      (Tree.witness (192 / 161) false)
      (Tree.split
        (Tree.witness (192 / 163) false)
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.witness (192 / 161) false)))))

private theorem cover2RRLLLLLLRRRRRRRR : Exterior true false true (⟨(3 / 8), (1 / 2), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 4), (0)⟩ : Box) :=
  check_sound true false true (⟨(3 / 8), (1 / 2), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 4), (0)⟩ : Box) 1 cover2RRLLLLLLRRRRRRRRTree (by decide +kernel)


private theorem cover2RRLLLLLLRRRRRRR : Exterior true false true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 4), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 4), (0)⟩ : Box) 0 = (⟨(1 / 4), (3 / 8), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 4), (0)⟩ : Box) 0 = (⟨(3 / 8), (1 / 2), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 4), (0)⟩ : Box) 0 (hl.symm ▸ cover2RRLLLLLLRRRRRRRL) (hr.symm ▸ cover2RRLLLLLLRRRRRRRR)


private theorem cover2RRLLLLLLRRRRRR : Exterior true false true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) 4 = (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) 4 = (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) 4 (hl.symm ▸ cover2RRLLLLLLRRRRRRL) (hr.symm ▸ cover2RRLLLLLLRRRRRRR)


private theorem cover2RRLLLLLLRRRRR : Exterior true false true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 3 = (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 3 = (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 3 (hl.symm ▸ cover2RRLLLLLLRRRRRL) (hr.symm ▸ cover2RRLLLLLLRRRRRR)


private theorem cover2RRLLLLLLRRRR : Exterior true false true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 = (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1), (-3 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 = (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 (hl.symm ▸ cover2RRLLLLLLRRRRL) (hr.symm ▸ cover2RRLLLLLLRRRRR)


private theorem cover2RRLLLLLLRRR : Exterior true false true (⟨(1 / 4), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 = (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 = (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 4), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 (hl.symm ▸ cover2RRLLLLLLRRRL) (hr.symm ▸ cover2RRLLLLLLRRRR)

public theorem cover2RRLLLLLLRRR_checked : Exterior true false true (⟨(1 / 4), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := cover2RRLLLLLLRRR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 149) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-50000000 / 38852541) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.witness (-50000000 / 38852541) false))
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.witness (5 / 32) false))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.witness (-50000000 / 38852541) false)))))
                (Tree.witness (-192 / 149) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (5 / 32) false)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.split
                      (Tree.witness (-192 / 149) false)
                      (Tree.witness (25000000 / 5300587) true)))))))))
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 149) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (-192 / 149) false))
              (Tree.witness (-50000000 / 38852541) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-192 / 149) false))))))
    (Tree.witness (-50000000 / 38852541) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLLLL : Exterior false true false (⟨(-23 / 128), (-367 / 2048), (-197 / 512), (-787 / 2048), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (131 / 512), (263 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-367 / 2048), (-197 / 512), (-787 / 2048), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-192 / 149) false))
            (Tree.witness (25000000 / 5300587) true)))))
    (Tree.witness (-50000000 / 38852541) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLLLR : Exterior false true false (⟨(-23 / 128), (-367 / 2048), (-787 / 2048), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (131 / 512), (263 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-367 / 2048), (-787 / 2048), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLLL : Exterior false true false (⟨(-23 / 128), (-367 / 2048), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (131 / 512), (263 / 1024)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-367 / 2048), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 1 = (⟨(-23 / 128), (-367 / 2048), (-197 / 512), (-787 / 2048), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-367 / 2048), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 1 = (⟨(-23 / 128), (-367 / 2048), (-787 / 2048), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-367 / 2048), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLLRLLTree : Tree :=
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
                (Tree.witness (5 / 32) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-50000000 / 38852541) false)
                          (Tree.witness (-1638027 / 6250000) true))
                        (Tree.witness (-192 / 149) false))))
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (-1638027 / 6250000) true))
                        (Tree.witness (15679283 / 100000000) false))))))
              (Tree.witness (5 / 32) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.witness (-192 / 149) false)))
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (25000000 / 5300587) true))
                        (Tree.witness (15679283 / 100000000) false)))
                    (Tree.witness (25000000 / 5300587) true))))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-192 / 149) false))
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-192 / 149) false)))
                  (Tree.witness (15679283 / 100000000) false))))))
        (Tree.witness (15679283 / 100000000) false)))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLLRLL : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (525 / 1024), (1051 / 2048), (37 / 64), (593 / 1024), (131 / 512), (263 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (525 / 1024), (1051 / 2048), (37 / 64), (593 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 149) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.split
                    (Tree.witness (-192 / 149) false)
                    (Tree.witness (-60607241 / 100000000) true))))
              (Tree.witness (-192 / 149) false))
            (Tree.witness (-50000000 / 38852541) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-192 / 149) false))
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-60607241 / 100000000) true)))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-60607241 / 100000000) true)))))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLLRLR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (37 / 64), (593 / 1024), (131 / 512), (263 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (37 / 64), (593 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLLRL : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (131 / 512), (263 / 1024)⟩ : Box) := by
  have hl : left (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 2 = (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (525 / 1024), (1051 / 2048), (37 / 64), (593 / 1024), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 2 = (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (37 / 64), (593 / 1024), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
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
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (25000000 / 5300587) true))))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-192 / 149) false))
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.witness (-192 / 149) false)
          (Tree.witness (15679283 / 100000000) false)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLLRR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (131 / 512), (263 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLLR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (131 / 512), (263 / 1024)⟩ : Box) := by
  have hl : left (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 1 = (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 1 = (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (131 / 512), (263 / 1024)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 0 = (⟨(-23 / 128), (-367 / 2048), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 0 = (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 149) false)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-50000000 / 38852541) false))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-192 / 149) false))
                (Tree.witness (-50000000 / 38852541) false))))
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
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-50000000 / 38852541) false))))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLRL : Exterior false true false (⟨(-23 / 128), (-367 / 2048), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-367 / 2048), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLRRLLTree : Tree :=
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
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (25000000 / 5300587) true)))))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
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
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))))))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLRRLL : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (525 / 1024), (1051 / 2048), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (525 / 1024), (1051 / 2048), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLRRLRLLLTree : Tree :=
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
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 149) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (25000000 / 5300587) true))))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-50000000 / 38852541) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-192 / 149) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (5 / 32) false)
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (-192 / 149) false))))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLRRLRLLL : Exterior false true false (⟨(-367 / 2048), (-733 / 4096), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (37 / 64), (1185 / 2048), (263 / 1024), (527 / 2048)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-733 / 4096), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (37 / 64), (1185 / 2048), (263 / 1024), (527 / 2048)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLRRLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLRRLRLLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 149) false)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 149) false)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (5 / 32) false)
              (Tree.witness (-50000000 / 38852541) false))))
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLRRLRLLRL : Exterior false true false (⟨(-733 / 4096), (-183 / 1024), (-197 / 512), (-1575 / 4096), (1051 / 2048), (263 / 512), (37 / 64), (1185 / 2048), (263 / 1024), (527 / 2048)⟩ : Box) :=
  check_sound false true false (⟨(-733 / 4096), (-183 / 1024), (-197 / 512), (-1575 / 4096), (1051 / 2048), (263 / 512), (37 / 64), (1185 / 2048), (263 / 1024), (527 / 2048)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLRRLRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLRRLRLLRRLTree : Tree :=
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
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (192 / 41) true)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true)))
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
              (Tree.witness (5 / 32) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-60607241 / 100000000) true)))
                  (Tree.witness (15679283 / 100000000) false))))))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLRRLRLLRRL : Exterior false true false (⟨(-733 / 4096), (-183 / 1024), (-1575 / 4096), (-787 / 2048), (1051 / 2048), (2103 / 4096), (37 / 64), (1185 / 2048), (263 / 1024), (527 / 2048)⟩ : Box) :=
  check_sound false true false (⟨(-733 / 4096), (-183 / 1024), (-1575 / 4096), (-787 / 2048), (1051 / 2048), (2103 / 4096), (37 / 64), (1185 / 2048), (263 / 1024), (527 / 2048)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLRRLRLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLRRLRLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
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
            (Tree.witness (-60607241 / 100000000) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 149) false)
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-192 / 149) false))))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLRRLRLLRRR : Exterior false true false (⟨(-733 / 4096), (-183 / 1024), (-1575 / 4096), (-787 / 2048), (2103 / 4096), (263 / 512), (37 / 64), (1185 / 2048), (263 / 1024), (527 / 2048)⟩ : Box) :=
  check_sound false true false (⟨(-733 / 4096), (-183 / 1024), (-1575 / 4096), (-787 / 2048), (2103 / 4096), (263 / 512), (37 / 64), (1185 / 2048), (263 / 1024), (527 / 2048)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLRRLRLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLRRLRLLRR : Exterior false true false (⟨(-733 / 4096), (-183 / 1024), (-1575 / 4096), (-787 / 2048), (1051 / 2048), (263 / 512), (37 / 64), (1185 / 2048), (263 / 1024), (527 / 2048)⟩ : Box) := by
  have hl : left (⟨(-733 / 4096), (-183 / 1024), (-1575 / 4096), (-787 / 2048), (1051 / 2048), (263 / 512), (37 / 64), (1185 / 2048), (263 / 1024), (527 / 2048)⟩ : Box) 2 = (⟨(-733 / 4096), (-183 / 1024), (-1575 / 4096), (-787 / 2048), (1051 / 2048), (2103 / 4096), (37 / 64), (1185 / 2048), (263 / 1024), (527 / 2048)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-733 / 4096), (-183 / 1024), (-1575 / 4096), (-787 / 2048), (1051 / 2048), (263 / 512), (37 / 64), (1185 / 2048), (263 / 1024), (527 / 2048)⟩ : Box) 2 = (⟨(-733 / 4096), (-183 / 1024), (-1575 / 4096), (-787 / 2048), (2103 / 4096), (263 / 512), (37 / 64), (1185 / 2048), (263 / 1024), (527 / 2048)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-733 / 4096), (-183 / 1024), (-1575 / 4096), (-787 / 2048), (1051 / 2048), (263 / 512), (37 / 64), (1185 / 2048), (263 / 1024), (527 / 2048)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLRRLRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLRRLRLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLRRLRLLR : Exterior false true false (⟨(-733 / 4096), (-183 / 1024), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (37 / 64), (1185 / 2048), (263 / 1024), (527 / 2048)⟩ : Box) := by
  have hl : left (⟨(-733 / 4096), (-183 / 1024), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (37 / 64), (1185 / 2048), (263 / 1024), (527 / 2048)⟩ : Box) 1 = (⟨(-733 / 4096), (-183 / 1024), (-197 / 512), (-1575 / 4096), (1051 / 2048), (263 / 512), (37 / 64), (1185 / 2048), (263 / 1024), (527 / 2048)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-733 / 4096), (-183 / 1024), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (37 / 64), (1185 / 2048), (263 / 1024), (527 / 2048)⟩ : Box) 1 = (⟨(-733 / 4096), (-183 / 1024), (-1575 / 4096), (-787 / 2048), (1051 / 2048), (263 / 512), (37 / 64), (1185 / 2048), (263 / 1024), (527 / 2048)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-733 / 4096), (-183 / 1024), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (37 / 64), (1185 / 2048), (263 / 1024), (527 / 2048)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLRRLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLRRLRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLRRLRLL : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (37 / 64), (1185 / 2048), (263 / 1024), (527 / 2048)⟩ : Box) := by
  have hl : left (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (37 / 64), (1185 / 2048), (263 / 1024), (527 / 2048)⟩ : Box) 0 = (⟨(-367 / 2048), (-733 / 4096), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (37 / 64), (1185 / 2048), (263 / 1024), (527 / 2048)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (37 / 64), (1185 / 2048), (263 / 1024), (527 / 2048)⟩ : Box) 0 = (⟨(-733 / 4096), (-183 / 1024), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (37 / 64), (1185 / 2048), (263 / 1024), (527 / 2048)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (37 / 64), (1185 / 2048), (263 / 1024), (527 / 2048)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLRRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLRRLRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLRRLRLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLRRLRLR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (37 / 64), (1185 / 2048), (527 / 2048), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (37 / 64), (1185 / 2048), (527 / 2048), (33 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLRRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLRRLRL : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (37 / 64), (1185 / 2048), (263 / 1024), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (37 / 64), (1185 / 2048), (263 / 1024), (33 / 128)⟩ : Box) 4 = (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (37 / 64), (1185 / 2048), (263 / 1024), (527 / 2048)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (37 / 64), (1185 / 2048), (263 / 1024), (33 / 128)⟩ : Box) 4 = (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (37 / 64), (1185 / 2048), (527 / 2048), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (37 / 64), (1185 / 2048), (263 / 1024), (33 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLRRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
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
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.split
                    (Tree.witness (5 / 32) false)
                    (Tree.witness (-192 / 149) false))))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-192 / 149) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 149) false)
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
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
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
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-1638027 / 6250000) true)))))))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (15679283 / 100000000) false)))))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLRRLRR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (1185 / 2048), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (1185 / 2048), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLRRLR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) 3 = (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (37 / 64), (1185 / 2048), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) 3 = (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (1185 / 2048), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLRRL : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) 2 = (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (525 / 1024), (1051 / 2048), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) 2 = (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (1051 / 2048), (263 / 512), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLRRRLTree : Tree :=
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
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLRRRL : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (525 / 1024), (1051 / 2048), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (525 / 1024), (1051 / 2048), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-50000000 / 38852541) false))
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
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (25000000 / 5300587) true)))
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-192 / 149) false)))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))))))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-60607241 / 100000000) true))))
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
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLRRRRL : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (1051 / 2048), (263 / 512), (37 / 64), (1185 / 2048), (263 / 1024), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (1051 / 2048), (263 / 512), (37 / 64), (1185 / 2048), (263 / 1024), (33 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLRRRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 149) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-192 / 149) false))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 149) false)
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.witness (-192 / 149) false)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-50000000 / 38852541) false)))))
        (Tree.witness (-192 / 149) false)))
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.witness (-192 / 149) false))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLRRRRRLL : Exterior false true false (⟨(-367 / 2048), (-733 / 4096), (-787 / 2048), (-393 / 1024), (1051 / 2048), (263 / 512), (1185 / 2048), (593 / 1024), (263 / 1024), (527 / 2048)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-733 / 4096), (-787 / 2048), (-393 / 1024), (1051 / 2048), (263 / 512), (1185 / 2048), (593 / 1024), (263 / 1024), (527 / 2048)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLRRRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLRRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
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
                    (Tree.split
                      (Tree.witness (-192 / 149) false)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-192 / 149) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-192 / 149) false))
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
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))))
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
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (15679283 / 100000000) false)))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-50000000 / 38852541) false)))
            (Tree.witness (15679283 / 100000000) false)))))
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLRRRRRLR : Exterior false true false (⟨(-733 / 4096), (-183 / 1024), (-787 / 2048), (-393 / 1024), (1051 / 2048), (263 / 512), (1185 / 2048), (593 / 1024), (263 / 1024), (527 / 2048)⟩ : Box) :=
  check_sound false true false (⟨(-733 / 4096), (-183 / 1024), (-787 / 2048), (-393 / 1024), (1051 / 2048), (263 / 512), (1185 / 2048), (593 / 1024), (263 / 1024), (527 / 2048)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLRRRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLRRRRRL : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (1051 / 2048), (263 / 512), (1185 / 2048), (593 / 1024), (263 / 1024), (527 / 2048)⟩ : Box) := by
  have hl : left (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (1051 / 2048), (263 / 512), (1185 / 2048), (593 / 1024), (263 / 1024), (527 / 2048)⟩ : Box) 0 = (⟨(-367 / 2048), (-733 / 4096), (-787 / 2048), (-393 / 1024), (1051 / 2048), (263 / 512), (1185 / 2048), (593 / 1024), (263 / 1024), (527 / 2048)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (1051 / 2048), (263 / 512), (1185 / 2048), (593 / 1024), (263 / 1024), (527 / 2048)⟩ : Box) 0 = (⟨(-733 / 4096), (-183 / 1024), (-787 / 2048), (-393 / 1024), (1051 / 2048), (263 / 512), (1185 / 2048), (593 / 1024), (263 / 1024), (527 / 2048)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (1051 / 2048), (263 / 512), (1185 / 2048), (593 / 1024), (263 / 1024), (527 / 2048)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLRRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLRRRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLRRRRRRTree : Tree :=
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
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (25000000 / 5300587) true))))
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (25000000 / 5300587) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLRRRRRR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (1051 / 2048), (263 / 512), (1185 / 2048), (593 / 1024), (527 / 2048), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (1051 / 2048), (263 / 512), (1185 / 2048), (593 / 1024), (527 / 2048), (33 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLRRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLRRRRR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (1051 / 2048), (263 / 512), (1185 / 2048), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (1051 / 2048), (263 / 512), (1185 / 2048), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) 4 = (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (1051 / 2048), (263 / 512), (1185 / 2048), (593 / 1024), (263 / 1024), (527 / 2048)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (1051 / 2048), (263 / 512), (1185 / 2048), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) 4 = (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (1051 / 2048), (263 / 512), (1185 / 2048), (593 / 1024), (527 / 2048), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (1051 / 2048), (263 / 512), (1185 / 2048), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLRRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLRRRR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (1051 / 2048), (263 / 512), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (1051 / 2048), (263 / 512), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) 3 = (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (1051 / 2048), (263 / 512), (37 / 64), (1185 / 2048), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (1051 / 2048), (263 / 512), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) 3 = (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (1051 / 2048), (263 / 512), (1185 / 2048), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (1051 / 2048), (263 / 512), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLRRR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) 2 = (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (525 / 1024), (1051 / 2048), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) 2 = (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (1051 / 2048), (263 / 512), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLRR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) 1 = (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) 1 = (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) 0 = (⟨(-23 / 128), (-367 / 2048), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) 0 = (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (131 / 512), (33 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (131 / 512), (33 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (131 / 512), (33 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-50000000 / 38852541) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (-192 / 149) false)
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-50000000 / 38852541) false)))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRRL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (593 / 1024), (297 / 512), (131 / 512), (263 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (593 / 1024), (297 / 512), (131 / 512), (263 / 1024)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRRRLTree : Tree :=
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
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-192 / 149) false)))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 149) false)
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-192 / 149) false)))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 149) false)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (25000000 / 5300587) true)))))))
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-192 / 149) false))))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRRRL : Exterior false true false (⟨(-23 / 128), (-367 / 2048), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-367 / 2048), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRRRRLTree : Tree :=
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
            (Tree.witness (-1638027 / 6250000) true)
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
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRRRRL : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (525 / 1024), (263 / 512), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (525 / 1024), (263 / 512), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.witness (5 / 32) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRRRRRL : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (525 / 1024), (1051 / 2048), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (525 / 1024), (1051 / 2048), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRRRRRRLTree : Tree :=
  (Tree.split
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
      (Tree.witness (15679283 / 100000000) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-192 / 149) false))
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-50000000 / 38852541) false))))
              (Tree.witness (-1638027 / 6250000) true)))))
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
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-192 / 149) false)
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-1638027 / 6250000) true))))
                  (Tree.witness (25000000 / 5300587) true))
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
                      (Tree.witness (15679283 / 100000000) false)))))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (5 / 32) false)
              (Tree.witness (-1638027 / 6250000) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRRRRRRL : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (1051 / 2048), (263 / 512), (593 / 1024), (1187 / 2048), (263 / 1024), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (1051 / 2048), (263 / 512), (593 / 1024), (1187 / 2048), (263 / 1024), (33 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRRRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRRRRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (15679283 / 100000000) false)
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 149) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true)))))
      (Tree.witness (5 / 32) false)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRRRRRRR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (1051 / 2048), (263 / 512), (1187 / 2048), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (1051 / 2048), (263 / 512), (1187 / 2048), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRRRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRRRRRR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (1051 / 2048), (263 / 512), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (1051 / 2048), (263 / 512), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) 3 = (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (1051 / 2048), (263 / 512), (593 / 1024), (1187 / 2048), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (1051 / 2048), (263 / 512), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) 3 = (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (1051 / 2048), (263 / 512), (1187 / 2048), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (1051 / 2048), (263 / 512), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRRRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRRRRR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (525 / 1024), (263 / 512), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (525 / 1024), (263 / 512), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) 2 = (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (525 / 1024), (1051 / 2048), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (525 / 1024), (263 / 512), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) 2 = (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (1051 / 2048), (263 / 512), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (525 / 1024), (263 / 512), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRRRR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) 1 = (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (525 / 1024), (263 / 512), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) 1 = (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (525 / 1024), (263 / 512), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRRR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) 0 = (⟨(-23 / 128), (-367 / 2048), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) 0 = (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (593 / 1024), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (593 / 1024), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (593 / 1024), (297 / 512), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (593 / 1024), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (593 / 1024), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 3 = (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 3 = (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (593 / 1024), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLRR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLR_checked : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLR
private def cover7RLRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false))))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-64 / 23) true))
                (Tree.witness (15679283 / 100000000) false))))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-64 / 21) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-192 / 61) true)
                (Tree.split
                  (Tree.witness (-16 / 5) true)
                  (Tree.witness (-1638027 / 6250000) true)))))
          (Tree.split
            (Tree.witness (-192 / 5) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-64) false))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-64 / 19) true)))))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (15679283 / 100000000) false)))))

private theorem cover7RLRLRLL : Exterior false false false (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false false false (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 cover7RLRLRLLTree (by decide +kernel)

public theorem cover7RLRLRLL_checked : Exterior false false false (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) := cover7RLRLRLL

end CFM.Six.PhaseCover
