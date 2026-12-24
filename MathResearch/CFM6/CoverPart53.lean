module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover2RRLLLLLLLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-145 / 192) true)
              (Tree.witness (24 / 17) false)))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-3 / 4) true))
      (Tree.witness (-49 / 64) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-31 / 64) true)
        (Tree.witness (64 / 19) true))
      (Tree.witness (-41 / 64) true)))

private theorem cover2RRLLLLLLLLLLLL : Exterior true false true (⟨(0), (1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-1), (-3 / 4), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-1), (-3 / 4), (-1), (-1 / 2)⟩ : Box) 4 cover2RRLLLLLLLLLLLLTree (by decide +kernel)

private def cover2RRLLLLLLLLLLLRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 59) true)
            (Tree.split
              (Tree.witness (-77 / 96) true)
              (Tree.witness (64 / 45) false)))
          (Tree.witness (-19 / 24) true))
        (Tree.witness (-155 / 192) true))
      (Tree.witness (-13 / 16) true))
    (Tree.split
      (Tree.witness (24 / 17) false)
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 137) false)
          (Tree.split
            (Tree.witness (-49 / 64) true)
            (Tree.split
              (Tree.witness (-13 / 16) true)
              (Tree.witness (32 / 23) false))))
        (Tree.witness (-151 / 192) true))))

private theorem cover2RRLLLLLLLLLLLRLLLLL : Exterior true false true (⟨(0), (1 / 8), (0), (1 / 8), (-1), (-7 / 8), (-3 / 4), (-5 / 8), (-1), (-3 / 4)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 8), (0), (1 / 8), (-1), (-7 / 8), (-3 / 4), (-5 / 8), (-1), (-3 / 4)⟩ : Box) 4 cover2RRLLLLLLLLLLLRLLLLLTree (by decide +kernel)

private def cover2RRLLLLLLLLLLLRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-155 / 192) true)
              (Tree.witness (48 / 35) false))
            (Tree.split
              (Tree.witness (-19 / 24) true)
              (Tree.split
                (Tree.witness (64 / 47) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-17 / 48) true)
                    (Tree.witness (-157 / 192) true))
                  (Tree.witness (-5 / 6) true)))))
          (Tree.split
            (Tree.witness (-19 / 24) true)
            (Tree.split
              (Tree.witness (-5 / 6) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (96 / 71) false)
                      (Tree.witness (-23 / 64) true))
                    (Tree.witness (-13 / 16) true))
                  (Tree.witness (-53 / 64) true))
                (Tree.witness (-53 / 64) true)))))
        (Tree.witness (-79 / 96) true))
      (Tree.witness (-53 / 64) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 139) false)
          (Tree.split
            (Tree.witness (64 / 47) false)
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 47) false)
                (Tree.split
                  (Tree.witness (-37 / 96) true)
                  (Tree.witness (-157 / 192) true)))
              (Tree.witness (-19 / 48) true))))
        (Tree.witness (48 / 35) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 23) false)
                (Tree.witness (-157 / 192) true))
              (Tree.witness (24 / 17) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-37 / 96) true)
                  (Tree.witness (-79 / 96) true))
                (Tree.witness (-53 / 64) true))
              (Tree.witness (-37 / 96) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-157 / 192) true)
              (Tree.split
                (Tree.witness (192 / 139) false)
                (Tree.witness (-77 / 96) true)))
            (Tree.split
              (Tree.witness (-79 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-5 / 12) true)
                  (Tree.witness (48 / 35) false))
                (Tree.split
                  (Tree.witness (-13 / 32) true)
                  (Tree.witness (-161 / 192) true))))))
        (Tree.split
          (Tree.witness (64 / 47) false)
          (Tree.witness (-53 / 64) true)))))

private theorem cover2RRLLLLLLLLLLLRLLLLR : Exterior true false true (⟨(0), (1 / 8), (0), (1 / 8), (-1), (-7 / 8), (-5 / 8), (-1 / 2), (-1), (-3 / 4)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 8), (0), (1 / 8), (-1), (-7 / 8), (-5 / 8), (-1 / 2), (-1), (-3 / 4)⟩ : Box) 4 cover2RRLLLLLLLLLLLRLLLLRTree (by decide +kernel)


private theorem cover2RRLLLLLLLLLLLRLLLL : Exterior true false true (⟨(0), (1 / 8), (0), (1 / 8), (-1), (-7 / 8), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 8), (0), (1 / 8), (-1), (-7 / 8), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) 3 = (⟨(0), (1 / 8), (0), (1 / 8), (-1), (-7 / 8), (-3 / 4), (-5 / 8), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 8), (0), (1 / 8), (-1), (-7 / 8), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) 3 = (⟨(0), (1 / 8), (0), (1 / 8), (-1), (-7 / 8), (-5 / 8), (-1 / 2), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 8), (0), (1 / 8), (-1), (-7 / 8), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) 3 (hl.symm ▸ cover2RRLLLLLLLLLLLRLLLLL) (hr.symm ▸ cover2RRLLLLLLLLLLLRLLLLR)

private def cover2RRLLLLLLLLLLLRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-13 / 16) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 35) false)
              (Tree.split
                (Tree.witness (-151 / 192) true)
                (Tree.witness (-5 / 12) true)))
            (Tree.witness (-149 / 192) true))
          (Tree.witness (-19 / 24) true))
        (Tree.witness (-51 / 64) true)))
    (Tree.split
      (Tree.witness (-79 / 96) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-37 / 96) true)
                      (Tree.witness (-77 / 96) true))
                    (Tree.witness (-13 / 16) true))
                  (Tree.witness (-157 / 192) true))
                (Tree.witness (96 / 71) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-37 / 96) true)
                      (Tree.witness (-19 / 24) true))
                    (Tree.witness (-157 / 192) true))
                  (Tree.witness (-157 / 192) true))
                (Tree.split
                  (Tree.witness (-37 / 96) true)
                  (Tree.split
                    (Tree.witness (-5 / 12) true)
                    (Tree.witness (4 / 3) false)))))
            (Tree.split
              (Tree.split
                (Tree.witness (-157 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-27 / 64) true)
                    (Tree.witness (-155 / 192) true))
                  (Tree.witness (-155 / 192) true)))
              (Tree.split
                (Tree.witness (-79 / 96) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-13 / 32) true)
                    (Tree.witness (-51 / 64) true))
                  (Tree.witness (-155 / 192) true)))))
          (Tree.split
            (Tree.split
              (Tree.witness (-19 / 24) true)
              (Tree.split
                (Tree.witness (-161 / 192) true)
                (Tree.witness (48 / 35) false)))
            (Tree.witness (-53 / 64) true)))
        (Tree.witness (-19 / 24) true))))

private theorem cover2RRLLLLLLLLLLLRLLLR : Exterior true false true (⟨(0), (1 / 8), (0), (1 / 8), (-7 / 8), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 8), (0), (1 / 8), (-7 / 8), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) 3 cover2RRLLLLLLLLLLLRLLLRTree (by decide +kernel)


private theorem cover2RRLLLLLLLLLLLRLLL : Exterior true false true (⟨(0), (1 / 8), (0), (1 / 8), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 8), (0), (1 / 8), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) 2 = (⟨(0), (1 / 8), (0), (1 / 8), (-1), (-7 / 8), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 8), (0), (1 / 8), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) 2 = (⟨(0), (1 / 8), (0), (1 / 8), (-7 / 8), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 8), (0), (1 / 8), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) 2 (hl.symm ▸ cover2RRLLLLLLLLLLLRLLLL) (hr.symm ▸ cover2RRLLLLLLLLLLLRLLLR)

private def cover2RRLLLLLLLLLLLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192 / 55) true)
      (Tree.split
        (Tree.witness (-55 / 64) true)
        (Tree.witness (192 / 59) true)))
    (Tree.witness (-79 / 96) true))

private theorem cover2RRLLLLLLLLLLLRLLR : Exterior true false true (⟨(0), (1 / 8), (1 / 8), (1 / 4), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 8), (1 / 8), (1 / 4), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) 2 cover2RRLLLLLLLLLLLRLLRTree (by decide +kernel)


private theorem cover2RRLLLLLLLLLLLRLL : Exterior true false true (⟨(0), (1 / 8), (0), (1 / 4), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 8), (0), (1 / 4), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) 1 = (⟨(0), (1 / 8), (0), (1 / 8), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 8), (0), (1 / 4), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) 1 = (⟨(0), (1 / 8), (1 / 8), (1 / 4), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 8), (0), (1 / 4), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) 1 (hl.symm ▸ cover2RRLLLLLLLLLLLRLLL) (hr.symm ▸ cover2RRLLLLLLLLLLLRLLR)

private def cover2RRLLLLLLLLLLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-19 / 24) true)
        (Tree.split
          (Tree.witness (-55 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-77 / 96) true)
                  (Tree.split
                    (Tree.witness (-163 / 192) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-13 / 32) true)
                        (Tree.witness (-27 / 32) true))
                      (Tree.witness (-161 / 192) true))))
                (Tree.witness (-53 / 64) true))
              (Tree.witness (-41 / 48) true))
            (Tree.witness (-163 / 192) true))))
      (Tree.witness (-53 / 64) true))
    (Tree.witness (-55 / 64) true))

private theorem cover2RRLLLLLLLLLLLRLR : Exterior true false true (⟨(1 / 8), (1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) :=
  check_sound true false true (⟨(1 / 8), (1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) 1 cover2RRLLLLLLLLLLLRLRTree (by decide +kernel)


private theorem cover2RRLLLLLLLLLLLRL : Exterior true false true (⟨(0), (1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) 0 = (⟨(0), (1 / 8), (0), (1 / 4), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) 0 = (⟨(1 / 8), (1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) 0 (hl.symm ▸ cover2RRLLLLLLLLLLLRLL) (hr.symm ▸ cover2RRLLLLLLLLLLLRLR)

private def cover2RRLLLLLLLLLLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (64 / 47) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 23) false)
            (Tree.split
              (Tree.witness (-47 / 96) true)
              (Tree.witness (48 / 35) false)))
          (Tree.witness (-25 / 48) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-27 / 64) true)
              (Tree.witness (64 / 47) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-5 / 12) true)
                (Tree.split
                  (Tree.witness (-43 / 96) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-5 / 12) true)
                      (Tree.witness (-79 / 96) true))
                    (Tree.witness (-15 / 32) true))))
              (Tree.split
                (Tree.witness (96 / 71) false)
                (Tree.split
                  (Tree.witness (-51 / 64) true)
                  (Tree.split
                    (Tree.witness (-27 / 32) true)
                    (Tree.witness (96 / 71) false))))))
          (Tree.witness (-11 / 24) true))))
    (Tree.witness (64 / 21) true))

private theorem cover2RRLLLLLLLLLLLRRL : Exterior true false true (⟨(0), (1 / 8), (0), (1 / 4), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 8), (0), (1 / 4), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2)⟩ : Box) 1 cover2RRLLLLLLLLLLLRRLTree (by decide +kernel)

private def cover2RRLLLLLLLLLLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 23) false)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 137) false)
                (Tree.witness (-37 / 48) true))
              (Tree.witness (-77 / 96) true)))
          (Tree.witness (-1 / 2) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 32) true)
                (Tree.split
                  (Tree.witness (-5 / 12) true)
                  (Tree.witness (-19 / 48) true)))
              (Tree.witness (96 / 71) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-155 / 192) true)
                    (Tree.witness (-85 / 192) true))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-27 / 64) true)
                        (Tree.witness (-41 / 48) true))
                      (Tree.witness (-163 / 192) true))
                    (Tree.witness (-27 / 64) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-5 / 6) true)
                    (Tree.witness (-29 / 64) true))
                  (Tree.split
                    (Tree.witness (-27 / 32) true)
                    (Tree.witness (-41 / 96) true))))
              (Tree.witness (-157 / 192) true)))
          (Tree.witness (64 / 47) false)))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-157 / 192) true)
                    (Tree.witness (-47 / 96) true))
                  (Tree.split
                    (Tree.witness (-79 / 96) true)
                    (Tree.witness (-29 / 64) true)))
                (Tree.witness (-149 / 192) true))
              (Tree.witness (-79 / 96) true))
            (Tree.witness (-157 / 192) true))
          (Tree.split
            (Tree.witness (-29 / 64) true)
            (Tree.split
              (Tree.witness (-31 / 64) true)
              (Tree.split
                (Tree.witness (64 / 47) false)
                (Tree.witness (-151 / 192) true)))))))
    (Tree.split
      (Tree.witness (96 / 71) false)
      (Tree.split
        (Tree.witness (-139 / 192) true)
        (Tree.split
          (Tree.witness (-55 / 64) true)
          (Tree.witness (192 / 143) false)))))

private theorem cover2RRLLLLLLLLLLLRRR : Exterior true false true (⟨(1 / 8), (1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 8), (1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2)⟩ : Box) 1 cover2RRLLLLLLLLLLLRRRTree (by decide +kernel)


private theorem cover2RRLLLLLLLLLLLRR : Exterior true false true (⟨(0), (1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2)⟩ : Box) 0 = (⟨(0), (1 / 8), (0), (1 / 4), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2)⟩ : Box) 0 = (⟨(1 / 8), (1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2)⟩ : Box) 0 (hl.symm ▸ cover2RRLLLLLLLLLLLRRL) (hr.symm ▸ cover2RRLLLLLLLLLLLRRR)


private theorem cover2RRLLLLLLLLLLLR : Exterior true false true (⟨(0), (1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 4 = (⟨(0), (1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 4 = (⟨(0), (1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 4 (hl.symm ▸ cover2RRLLLLLLLLLLLRL) (hr.symm ▸ cover2RRLLLLLLLLLLLRR)


private theorem cover2RRLLLLLLLLLLL : Exterior true false true (⟨(0), (1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 3 = (⟨(0), (1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-1), (-3 / 4), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 3 = (⟨(0), (1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 3 (hl.symm ▸ cover2RRLLLLLLLLLLLL) (hr.symm ▸ cover2RRLLLLLLLLLLLR)

private def cover2RRLLLLLLLLLLRTree : Tree :=
  (Tree.split
    (Tree.witness (-60607241 / 100000000) true)
    (Tree.split
      (Tree.witness (-77 / 96) true)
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
                        (Tree.witness (-85 / 192) true)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-96 / 59) false)
                            (Tree.witness (-19 / 24) true))
                          (Tree.witness (-89 / 192) true)))
                      (Tree.split
                        (Tree.witness (-3 / 4) true)
                        (Tree.witness (-64 / 39) false)))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (96 / 73) false)
                        (Tree.split
                          (Tree.witness (-79 / 96) true)
                          (Tree.witness (96 / 71) false)))
                      (Tree.witness (-13 / 16) true)))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-149 / 192) true)
                        (Tree.split
                          (Tree.witness (-53 / 64) true)
                          (Tree.witness (-91 / 192) true)))
                      (Tree.witness (-157 / 192) true))
                    (Tree.witness (-53 / 64) true)))
                (Tree.witness (-15 / 32) true)))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-155 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-103 / 192) true)
                    (Tree.witness (-65 / 96) true))
                  (Tree.witness (-60607241 / 100000000) true)))))
          (Tree.split
            (Tree.split
              (Tree.witness (-133 / 192) true)
              (Tree.split
                (Tree.witness (-79 / 96) true)
                (Tree.witness (96 / 73) false)))
            (Tree.witness (-77 / 96) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-5 / 6) true)
                (Tree.split
                  (Tree.witness (-15 / 32) true)
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-157 / 192) true)))))

private theorem cover2RRLLLLLLLLLLR : Exterior true false true (⟨(0), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 3 cover2RRLLLLLLLLLLRTree (by decide +kernel)


private theorem cover2RRLLLLLLLLLL : Exterior true false true (⟨(0), (1 / 4), (0), (1 / 4), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (0), (1 / 4), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 2 = (⟨(0), (1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (0), (1 / 4), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 2 = (⟨(0), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (0), (1 / 4), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 2 (hl.symm ▸ cover2RRLLLLLLLLLLL) (hr.symm ▸ cover2RRLLLLLLLLLLR)

private def cover2RRLLLLLLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (24 / 7) true)
      (Tree.split
        (Tree.witness (-27 / 32) true)
        (Tree.witness (16 / 5) true)))
    (Tree.split
      (Tree.witness (-49 / 64) true)
      (Tree.split
        (Tree.witness (-85 / 96) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (16 / 5) true)
              (Tree.witness (-161 / 192) true))
            (Tree.witness (-157 / 192) true))
          (Tree.witness (-83 / 96) true)))))

private theorem cover2RRLLLLLLLLLR : Exterior true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 2 cover2RRLLLLLLLLLRTree (by decide +kernel)


private theorem cover2RRLLLLLLLLL : Exterior true false true (⟨(0), (1 / 4), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(0), (1 / 4), (0), (1 / 4), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 1 (hl.symm ▸ cover2RRLLLLLLLLLL) (hr.symm ▸ cover2RRLLLLLLLLLR)

private def cover2RRLLLLLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-133 / 192) true)
        (Tree.split
          (Tree.witness (-41 / 48) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-19 / 24) true)
                    (Tree.witness (192 / 139) false))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-51 / 64) true)
                            (Tree.witness (1 / 64) false))
                          (Tree.witness (-5 / 6) true))
                        (Tree.witness (-83 / 96) true))
                      (Tree.witness (-163 / 192) true))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-85 / 192) true)
                        (Tree.witness (192 / 139) false))
                      (Tree.split
                        (Tree.split
                          (Tree.witness (4 / 3) false)
                          (Tree.split
                            (Tree.split
                              (Tree.witness (-79 / 96) true)
                              (Tree.witness (-101 / 192) true))
                            (Tree.split
                              (Tree.witness (-5 / 6) true)
                              (Tree.witness (-91 / 192) true))))
                        (Tree.witness (96 / 71) false)))))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (-41 / 48) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-11 / 24) true)
                        (Tree.witness (-13 / 16) true))
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-25 / 32) true)
                            (Tree.split
                              (Tree.witness (-55 / 64) true)
                              (Tree.witness (-47 / 96) true)))
                          (Tree.witness (-53 / 64) true))
                        (Tree.witness (-41 / 48) true))))))
              (Tree.split
                (Tree.split
                  (Tree.witness (-151 / 192) true)
                  (Tree.split
                    (Tree.witness (-173 / 192) true)
                    (Tree.witness (32 / 23) false)))
                (Tree.witness (-161 / 192) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-163 / 192) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (192 / 7) false)
                        (Tree.witness (-155 / 192) true))
                      (Tree.witness (64) false)))
                  (Tree.split
                    (Tree.witness (-169 / 192) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (1 / 192) false)
                          (Tree.split
                            (Tree.witness (192 / 7) false)
                            (Tree.witness (-1 / 96) false)))
                        (Tree.witness (-161 / 192) true))
                      (Tree.witness (-1 / 48) false))))
                (Tree.witness (-13 / 16) true))
              (Tree.witness (-41 / 48) true)))))
      (Tree.witness (-151 / 192) true))
    (Tree.witness (-77 / 96) true))

private theorem cover2RRLLLLLLLLR : Exterior true false true (⟨(1 / 4), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 1 cover2RRLLLLLLLLRTree (by decide +kernel)


private theorem cover2RRLLLLLLLL : Exterior true false true (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(0), (1 / 4), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 0 (hl.symm ▸ cover2RRLLLLLLLLL) (hr.symm ▸ cover2RRLLLLLLLLR)

private def cover2RRLLLLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (96 / 71) false)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-53 / 96) true)
                (Tree.witness (192 / 151) false))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-127 / 192) true)))
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.split
        (Tree.witness (192 / 67) true)
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 65) true)
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 65) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 65) true)
                  (Tree.witness (-19 / 24) true))
                (Tree.witness (3) true)))
            (Tree.witness (-25 / 48) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-91 / 192) true)
                (Tree.witness (48 / 35) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 139) false)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-101 / 192) true)
                          (Tree.split
                            (Tree.witness (192 / 139) false)
                            (Tree.witness (-60607241 / 100000000) true)))
                        (Tree.witness (192 / 7) false))
                      (Tree.witness (-60607241 / 100000000) true))))
                (Tree.witness (64 / 47) false)))
            (Tree.witness (-19 / 32) true)))
        (Tree.witness (-127 / 192) true))
      (Tree.split
        (Tree.witness (48 / 35) false)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-19 / 24) true)
            (Tree.witness (-139 / 192) true))))))

private theorem cover2RRLLLLLLLR : Exterior true false true (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 0 cover2RRLLLLLLLRTree (by decide +kernel)


private theorem cover2RRLLLLLLL : Exterior true false true (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover2RRLLLLLLLL) (hr.symm ▸ cover2RRLLLLLLLR)

public theorem cover2RRLLLLLLL_checked : Exterior true false true (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) := cover2RRLLLLLLL
private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.witness (25000000 / 5300587) true))))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-50000000 / 18699419) true)))
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.witness (-29 / 48) true)))))
            (Tree.witness (-50000000 / 18699419) true)))))
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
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
                              (Tree.witness (-50000000 / 18699419) true)
                              (Tree.witness (25000000 / 5300587) true)))))
                      (Tree.witness (-50000000 / 18699419) true)))))
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-60607241 / 100000000) true)
                          (Tree.split
                            (Tree.witness (-50000000 / 18699419) true)
                            (Tree.split
                              (Tree.witness (-50000000 / 18699419) true)
                              (Tree.witness (-60607241 / 100000000) true))))
                        (Tree.split
                          (Tree.witness (-60607241 / 100000000) true)
                          (Tree.split
                            (Tree.witness (-50000000 / 18699419) true)
                            (Tree.split
                              (Tree.witness (-50000000 / 18699419) true)
                              (Tree.split
                                (Tree.split
                                  (Tree.witness (25000000 / 5300587) true)
                                  (Tree.split
                                    (Tree.witness (-60607241 / 100000000) true)
                                    (Tree.witness (25000000 / 5300587) true)))
                                (Tree.witness (-50000000 / 18699419) true))))))
                      (Tree.witness (-50000000 / 18699419) true))))))
            (Tree.witness (-50000000 / 18699419) true))))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) 3 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRRTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRR_checked : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) := cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRR
private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLRTree : Tree :=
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
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.split
                          (Tree.witness (-50000000 / 38852541) false)
                          (Tree.witness (15679283 / 100000000) false)))
                      (Tree.witness (15679283 / 100000000) false)))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.split
                          (Tree.witness (-50000000 / 38852541) false)
                          (Tree.witness (15679283 / 100000000) false)))
                      (Tree.witness (15679283 / 100000000) false))))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-50000000 / 18699419) true))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-50000000 / 38852541) false)))))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.witness (15679283 / 100000000) false)))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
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
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-192 / 149) false))))
      (Tree.witness (15679283 / 100000000) false)))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (37 / 64), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (37 / 64), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) 4 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLRTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLR_checked : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (37 / 64), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) := cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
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
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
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
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.split
                        (Tree.witness (-17 / 64) true)
                        (Tree.witness (-60607241 / 100000000) true)))
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (33 / 128), (17 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLRRTree : Tree :=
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
                (Tree.witness (-29 / 48) true))))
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
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-17 / 64) true)))))
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true)))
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
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-60607241 / 100000000) true)))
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
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (33 / 128), (17 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (33 / 128), (17 / 64)⟩ : Box) 0 = (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (33 / 128), (17 / 64)⟩ : Box) 0 = (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (33 / 128), (17 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLRR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLR_checked : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (33 / 128), (17 / 64)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (1 / 4), (65 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (1 / 4), (65 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLLTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLL_checked : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (1 / 4), (65 / 256)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLRLTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLRL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (131 / 256), (525 / 1024), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (131 / 256), (525 / 1024), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLRRLTree : Tree :=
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
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true)))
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
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLRRL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (131 / 512), (33 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLRRRLTree : Tree :=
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
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLRRRL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (525 / 1024), (263 / 512), (593 / 1024), (297 / 512), (131 / 512), (263 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (525 / 1024), (263 / 512), (593 / 1024), (297 / 512), (131 / 512), (263 / 1024)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLRRRRTree : Tree :=
  (Tree.split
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
                  (Tree.witness (-192 / 149) false))
                (Tree.witness (25000000 / 5300587) true))))))
      (Tree.witness (25000000 / 5300587) true))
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
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-192 / 149) false))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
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
                        (Tree.witness (15679283 / 100000000) false))
                      (Tree.witness (25000000 / 5300587) true))))
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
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
                      (Tree.witness (192 / 41) true))))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (192 / 41) true))
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.witness (192 / 41) true))))))
      (Tree.witness (192 / 41) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLRRRR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (525 / 1024), (263 / 512), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (525 / 1024), (263 / 512), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLRRR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (525 / 1024), (263 / 512), (593 / 1024), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (525 / 1024), (263 / 512), (593 / 1024), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (525 / 1024), (263 / 512), (593 / 1024), (297 / 512), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (525 / 1024), (263 / 512), (593 / 1024), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (525 / 1024), (263 / 512), (593 / 1024), (297 / 512), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (525 / 1024), (263 / 512), (593 / 1024), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLRR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (525 / 1024), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (525 / 1024), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 3 = (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (525 / 1024), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 3 = (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (525 / 1024), (263 / 512), (593 / 1024), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (525 / 1024), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 2 = (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (131 / 256), (525 / 1024), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 2 = (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (525 / 1024), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLRR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLR_checked : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.witness (-50000000 / 38852541) false))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (192 / 41) true)))
                  (Tree.witness (-39 / 64) true))
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-60607241 / 100000000) true)))))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-50000000 / 38852541) false))))))
        (Tree.witness (-50000000 / 38852541) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-59 / 96) true))))
        (Tree.witness (-50000000 / 38852541) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-39 / 64) true)
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (33 / 128), (67 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLLTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLL_checked : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (33 / 128), (67 / 256)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRLLLLLLTree : Tree :=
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
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.witness (15679283 / 100000000) false))))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (15679283 / 100000000) false))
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
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (25000000 / 5300587) true)))))))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRLLLLLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRLLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRLLLLLRLLTree : Tree :=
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
                      (Tree.witness (-1638027 / 6250000) true))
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

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRLLLLLRLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRLLLLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRLLLLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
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
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.split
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
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (25000000 / 5300587) true))))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-13 / 48) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-17 / 64) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-60607241 / 100000000) true))))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRLLLLLRLRL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (33 / 128), (17 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRLLLLLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRLLLLLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-17 / 64) true)
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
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
          (Tree.witness (-13 / 48) true))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRLLLLLRLRR : Exterior false true false (⟨(-43 / 256), (-21 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-43 / 256), (-21 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (33 / 128), (17 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRLLLLLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRLLLLLRLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (33 / 128), (17 / 64)⟩ : Box) 0 = (⟨(-11 / 64), (-43 / 256), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (33 / 128), (17 / 64)⟩ : Box) 0 = (⟨(-43 / 256), (-21 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (33 / 128), (17 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRLLLLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRLLLLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRLLLLLRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (17 / 64)⟩ : Box) 4 = (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (17 / 64)⟩ : Box) 4 = (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (17 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRLLLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRLLLLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRLLLLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRLLLLLRRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRLLLLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRLLLLLRRRLTree : Tree :=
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
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true)))))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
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
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (5 / 32) false))))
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
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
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
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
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
                    (Tree.witness (-1638027 / 6250000) true))))))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRLLLLLRRRL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRLLLLLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRLLLLLRRRRTree : Tree :=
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
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRLLLLLRRRR : Exterior false true false (⟨(-43 / 256), (-21 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-43 / 256), (-21 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRLLLLLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRLLLLLRRR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 0 = (⟨(-11 / 64), (-43 / 256), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 0 = (⟨(-43 / 256), (-21 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRLLLLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRLLLLLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRLLLLLRR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 4 = (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 4 = (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRLLLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRLLLLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRLLLLLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 3 = (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 3 = (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRLLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRLLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRLLLLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 2 = (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 2 = (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRLLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (15679283 / 100000000) false))))
    (Tree.split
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
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (25000000 / 5300587) true))))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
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
                            (Tree.split
                              (Tree.witness (25000000 / 5300587) true)
                              (Tree.witness (15679283 / 100000000) false))
                            (Tree.witness (25000000 / 5300587) true)))
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-60607241 / 100000000) true)
                            (Tree.witness (25000000 / 5300587) true))
                          (Tree.split
                            (Tree.witness (-60607241 / 100000000) true)
                            (Tree.witness (-1638027 / 6250000) true))))
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (15679283 / 100000000) false)
                            (Tree.witness (25000000 / 5300587) true))
                          (Tree.witness (15679283 / 100000000) false))
                        (Tree.witness (-60607241 / 100000000) true))
                      (Tree.witness (-60607241 / 100000000) true))))))
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRLLLLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRLLLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 1 = (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 1 = (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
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
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (15679283 / 100000000) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRLLLR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRLLL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 0 = (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 0 = (⟨(-21 / 128), (-5 / 32), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRLLRTree : Tree :=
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
                (Tree.witness (-13 / 48) true)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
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
                      (Tree.split
                        (Tree.witness (-17 / 64) true)
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.witness (-60607241 / 100000000) true)))
                      (Tree.witness (-1638027 / 6250000) true))))
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (25000000 / 5300587) true)))))
    (Tree.split
      (Tree.witness (-13 / 48) true)
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (25000000 / 5300587) true)))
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
                  (Tree.witness (-17 / 64) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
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
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-1638027 / 6250000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRLLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRLL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (9 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (9 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (9 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (5 / 32) false)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (15679283 / 100000000) false)))
                    (Tree.witness (15679283 / 100000000) false))))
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
                                (Tree.witness (15679283 / 100000000) false)
                                (Tree.witness (-1638027 / 6250000) true))
                              (Tree.witness (15679283 / 100000000) false)))
                          (Tree.split
                            (Tree.witness (192 / 41) true)
                            (Tree.split
                              (Tree.witness (-60607241 / 100000000) true)
                              (Tree.split
                                (Tree.witness (15679283 / 100000000) false)
                                (Tree.split
                                  (Tree.split
                                    (Tree.witness (15679283 / 100000000) false)
                                    (Tree.witness (25000000 / 5300587) true))
                                  (Tree.witness (15679283 / 100000000) false))))))
                        (Tree.witness (15679283 / 100000000) false)))
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.witness (-60607241 / 100000000) true)))
                    (Tree.witness (15679283 / 100000000) false))))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false))))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRLRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-1638027 / 6250000) true)))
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
                        (Tree.split
                          (Tree.witness (5 / 32) false)
                          (Tree.witness (25000000 / 5300587) true)))
                      (Tree.witness (25000000 / 5300587) true)))))
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-17 / 64) true)
                        (Tree.witness (15679283 / 100000000) false))
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-1638027 / 6250000) true))))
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
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.witness (15679283 / 100000000) false))))
              (Tree.witness (15679283 / 100000000) false))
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
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-1638027 / 6250000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRLRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (37 / 64), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (37 / 64), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (37 / 64), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (37 / 64), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (37 / 64), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRLR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRL_checked : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRL
private def cover6RLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-23 / 64) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-37 / 96) true)
              (Tree.split
                (Tree.witness (-37 / 96) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (23 / 192) false)
                    (Tree.witness (-19 / 48) true))
                  (Tree.witness (-19 / 48) true)))))
          (Tree.witness (-25 / 64) true))
        (Tree.witness (-3 / 8) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (-17 / 48) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-6 / 5) true)
                  (Tree.witness (-71 / 192) true))
                (Tree.witness (5 / 48) false))))
          (Tree.witness (-71 / 192) true))
        (Tree.witness (-17 / 48) true))
      (Tree.split
        (Tree.split
          (Tree.witness (19 / 192) false)
          (Tree.witness (-67 / 192) true))
        (Tree.witness (7 / 192) false))))

private theorem cover6RLRRL : Exterior false false true (⟨(0), (1), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false false true (⟨(0), (1), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 cover6RLRRLTree (by decide +kernel)

private def cover6RLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-5 / 16) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-11 / 24) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-43 / 96) true)))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.witness (-7 / 16) true)
          (Tree.split
            (Tree.witness (-25 / 64) true)
            (Tree.witness (11 / 64) false))))
      (Tree.split
        (Tree.split
          (Tree.witness (-11 / 24) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (31 / 192) false)
                (Tree.witness (-47 / 96) true))
              (Tree.witness (-11 / 24) true))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (-47 / 96) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-11 / 24) true))
                (Tree.witness (-91 / 192) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-5 / 12) true)
                      (Tree.witness (31 / 192) false))
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-43 / 96) true))
                (Tree.witness (-91 / 192) true)))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (-41 / 96) true)
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.witness (7 / 64) false))))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.witness (-15 / 32) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-29 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-95 / 192) true)
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-25 / 48) true))
                (Tree.witness (-103 / 192) true)))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-95 / 192) true))
                (Tree.witness (-17 / 32) true))))))
      (Tree.split
        (Tree.split
          (Tree.witness (-47 / 96) true)
          (Tree.witness (-97 / 192) true))
        (Tree.witness (-33 / 64) true))))

private theorem cover6RLRRRL : Exterior false false true (⟨(0), (1 / 2), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false false true (⟨(0), (1 / 2), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 cover6RLRRRLTree (by decide +kernel)

private def cover6RLRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (25 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-48 / 37) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (-77 / 192) true)
                  (Tree.witness (15679283 / 100000000) false))))
            (Tree.witness (23 / 192) false)))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-25 / 64) true)
          (Tree.witness (-192 / 139) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (-96 / 65) true)
            (Tree.witness (15679283 / 100000000) false)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-11 / 24) true))
              (Tree.witness (-7 / 16) true))
            (Tree.witness (-41 / 96) true))
          (Tree.split
            (Tree.witness (32 / 5) false)
            (Tree.split
              (Tree.witness (7 / 64) false)
              (Tree.witness (192 / 29) false))))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (25000000 / 5300587) false)
            (Tree.witness (15679283 / 100000000) false))))
      (Tree.split
        (Tree.witness (-89 / 192) true)
        (Tree.split
          (Tree.witness (-85 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 7) false)
                (Tree.witness (-89 / 192) true))
              (Tree.witness (25000000 / 5300587) false))
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1 / 2) true))
              (Tree.witness (-1 / 2) true)))))))

private theorem cover6RLRRRRL : Exterior false false true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false false true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 cover6RLRRRRLTree (by decide +kernel)

private def cover6RLRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (11 / 96) false)
          (Tree.split
            (Tree.witness (5 / 48) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-192 / 143) true))
              (Tree.witness (17 / 192) false))))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-43 / 96) true)
            (Tree.split
              (Tree.witness (-64 / 47) true)
              (Tree.witness (-23 / 48) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) true)
              (Tree.witness (-89 / 192) true))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) true)
              (Tree.witness (-89 / 192) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (-64 / 45) true)
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (1 / 24) false)))
          (Tree.split
            (Tree.witness (11 / 96) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-192 / 139) true))
              (Tree.witness (1 / 32) false))))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-89 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 12) false)
              (Tree.witness (-15 / 32) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (1 / 24) false)
                  (Tree.witness (1 / 16) false))
                (Tree.witness (-89 / 192) true))
              (Tree.witness (-89 / 192) true))))
        (Tree.witness (5 / 64) false))
      (Tree.witness (-31 / 64) true)))

private theorem cover6RLRRRRR : Exterior false false true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false false true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 cover6RLRRRRRTree (by decide +kernel)


private theorem cover6RLRRRR : Exterior false false true (⟨(1 / 2), (1), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(1 / 2), (1), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover6RLRRRRL) (hr.symm ▸ cover6RLRRRRR)


private theorem cover6RLRRR : Exterior false false true (⟨(0), (1), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(0), (1 / 2), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(1 / 2), (1), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover6RLRRRL) (hr.symm ▸ cover6RLRRRR)


private theorem cover6RLRR : Exterior false false true (⟨(0), (1), (-1), (0), (0), (1), (0), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (0), (1), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (0), (1), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1), (-1), (0), (0), (1), (0), (1), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover6RLRRL) (hr.symm ▸ cover6RLRRR)

public theorem cover6RLRR_checked : Exterior false false true (⟨(0), (1), (-1), (0), (0), (1), (0), (1), (-1), (1)⟩ : Box) := cover6RLRR
private def cover7RLRLLTree : Tree :=
  (Tree.witness (19 / 96) false)

private theorem cover7RLRLL : Exterior false false false (⟨(0), (1), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false false false (⟨(0), (1), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 0 cover7RLRLLTree (by decide +kernel)

public theorem cover7RLRLL_checked : Exterior false false false (⟨(0), (1), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := cover7RLRLL
private def cover7RLRLRLRLTree : Tree :=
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
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-5 / 16) true))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (192 / 115) false))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (192 / 113) false))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (192 / 125) false)
                  (Tree.witness (15679283 / 100000000) false))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (19 / 192) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (64 / 15) true)
                        (Tree.witness (19 / 192) false))
                      (Tree.split
                        (Tree.split
                          (Tree.witness (17 / 192) false)
                          (Tree.witness (4) true))
                        (Tree.witness (17 / 192) false))))
                  (Tree.witness (5 / 64) false))
                (Tree.split
                  (Tree.witness (32 / 21) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (11 / 96) false)
                      (Tree.witness (3 / 32) false))
                    (Tree.witness (96 / 61) false))))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (192 / 125) false)
                      (Tree.split
                        (Tree.witness (192 / 125) false)
                        (Tree.witness (-9 / 32) true))))
                  (Tree.witness (7 / 96) false))))))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (32 / 19) false))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (1 / 12) false)))))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover7RLRLRLRL : Exterior false false false (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false false false (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 cover7RLRLRLRLTree (by decide +kernel)

public theorem cover7RLRLRLRL_checked : Exterior false false false (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) := cover7RLRLRLRL

end CFM.Six.PhaseCover
