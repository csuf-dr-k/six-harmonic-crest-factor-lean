module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover2RRLLLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (32) false)
        (Tree.witness (-85 / 96) true))
      (Tree.witness (64) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 137) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 3) false)
                  (Tree.witness (64 / 47) false))
                (Tree.witness (192 / 7) false))
              (Tree.witness (48 / 35) false)))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (64 / 3) false)
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.split
          (Tree.witness (48 / 35) false)
          (Tree.witness (-149 / 192) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 45) false)
            (Tree.split
              (Tree.witness (-1 / 24) false)
              (Tree.witness (192 / 139) false)))
          (Tree.split
            (Tree.witness (-2 / 3) true)
            (Tree.witness (16) false)))
        (Tree.split
          (Tree.witness (32 / 23) false)
          (Tree.split
            (Tree.witness (-3 / 4) true)
            (Tree.witness (192 / 11) false))))))

private theorem cover2RRLLLRLLL : Exterior true false true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 cover2RRLLLRLLLTree (by decide +kernel)

private def cover2RRLLLRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-5 / 192) false)
      (Tree.witness (-1) true))
    (Tree.witness (-179 / 192) true))

private theorem cover2RRLLLRLLRL : Exterior true false true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 cover2RRLLLRLLRLTree (by decide +kernel)

private def cover2RRLLLRLLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (16) false)
              (Tree.witness (-1 / 48) false))
            (Tree.witness (192 / 13) false))
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 47) false)
              (Tree.split
                (Tree.witness (-23 / 24) true)
                (Tree.witness (192 / 143) false)))
            (Tree.split
              (Tree.witness (96 / 5) false)
              (Tree.split
                (Tree.witness (-31 / 32) true)
                (Tree.witness (96 / 7) false)))))
        (Tree.witness (192 / 11) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-89 / 192) true)
          (Tree.witness (192 / 145) false))
        (Tree.split
          (Tree.split
            (Tree.witness (4 / 3) false)
            (Tree.witness (12) false))
          (Tree.witness (192 / 145) false))))
    (Tree.split
      (Tree.witness (-1 / 24) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-29 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 49) false)
              (Tree.split
                (Tree.witness (-3 / 64) false)
                (Tree.witness (-11 / 24) true)))
            (Tree.split
              (Tree.witness (96 / 77) false)
              (Tree.split
                (Tree.witness (-5 / 96) false)
                (Tree.witness (-23 / 48) true)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-7 / 192) false)
                (Tree.witness (-91 / 192) true))
              (Tree.witness (-1 / 32) false))
            (Tree.split
              (Tree.witness (32 / 3) false)
              (Tree.witness (-7 / 192) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 49) false)
              (Tree.split
                (Tree.witness (-1 / 16) false)
                (Tree.witness (192 / 151) false)))
            (Tree.split
              (Tree.witness (96 / 77) false)
              (Tree.witness (-7 / 192) false)))))))

private theorem cover2RRLLLRLLRRLLL : Exterior true false true (⟨(1 / 2), (3 / 4), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (3 / 4), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 3 cover2RRLLLRLLRRLLLTree (by decide +kernel)

private def cover2RRLLLRLLRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192 / 13) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-97 / 192) true)
          (Tree.split
            (Tree.witness (64 / 51) false)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (32 / 3) false))))
        (Tree.witness (64 / 5) false)))
    (Tree.split
      (Tree.witness (-3 / 64) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-91 / 192) true)
            (Tree.split
              (Tree.witness (-31 / 64) true)
              (Tree.witness (-23 / 48) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-23 / 48) true)
                    (Tree.split
                      (Tree.witness (96 / 77) false)
                      (Tree.witness (192 / 19) false)))
                  (Tree.witness (12) false))
                (Tree.witness (-97 / 192) true))
              (Tree.split
                (Tree.witness (-11 / 192) false)
                (Tree.witness (-95 / 192) true)))
            (Tree.split
              (Tree.witness (64 / 7) false)
              (Tree.split
                (Tree.witness (-1 / 16) false)
                (Tree.witness (-49 / 96) true)))))
        (Tree.split
          (Tree.witness (192 / 19) false)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 17) false)
              (Tree.witness (-5 / 96) false))
            (Tree.witness (192 / 19) false))))))

private theorem cover2RRLLLRLLRRLLR : Exterior true false true (⟨(1 / 2), (3 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (3 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 3 cover2RRLLLRLLRRLLRTree (by decide +kernel)


private theorem cover2RRLLLRLLRRLL : Exterior true false true (⟨(1 / 2), (3 / 4), (0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (3 / 4), (0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 = (⟨(1 / 2), (3 / 4), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (3 / 4), (0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 = (⟨(1 / 2), (3 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (3 / 4), (0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 (hl.symm ▸ cover2RRLLLRLLRRLLL) (hr.symm ▸ cover2RRLLLRLLRRLLR)

private def cover2RRLLLRLLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 73) false)
              (Tree.witness (-173 / 192) true))
            (Tree.witness (-95 / 96) true))
          (Tree.witness (-175 / 192) true))
        (Tree.witness (192 / 143) false))
      (Tree.split
        (Tree.witness (-1) true)
        (Tree.witness (192 / 161) false)))
    (Tree.split
      (Tree.split
        (Tree.witness (-181 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 37) false)
              (Tree.split
                (Tree.witness (-157 / 192) true)
                (Tree.witness (32 / 3) false)))
            (Tree.witness (96 / 77) false))
          (Tree.witness (64 / 5) false)))
      (Tree.split
        (Tree.witness (-1) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (16 / 13) false)
                (Tree.split
                  (Tree.witness (-3 / 64) false)
                  (Tree.witness (96 / 79) false)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-31 / 32) true)
                  (Tree.witness (96 / 79) false))
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-95 / 192) true)
                      (Tree.witness (96 / 83) false))
                    (Tree.witness (192 / 23) false)))))
            (Tree.split
              (Tree.witness (192 / 167) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (192 / 155) false))
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (192 / 163) false)))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 17) false)
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (96 / 79) false)))
              (Tree.witness (192 / 19) false))
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 17) false)
                (Tree.witness (-1) true))
              (Tree.witness (-95 / 96) true)))))))

private theorem cover2RRLLLRLLRRLR : Exterior true false true (⟨(1 / 2), (3 / 4), (1 / 4), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (3 / 4), (1 / 4), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 cover2RRLLLRLLRRLRTree (by decide +kernel)


private theorem cover2RRLLLRLLRRL : Exterior true false true (⟨(1 / 2), (3 / 4), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (3 / 4), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 = (⟨(1 / 2), (3 / 4), (0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (3 / 4), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 = (⟨(1 / 2), (3 / 4), (1 / 4), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (3 / 4), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 (hl.symm ▸ cover2RRLLLRLLRRLL) (hr.symm ▸ cover2RRLLLRLLRRLR)

private def cover2RRLLLRLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (64 / 5) false)
        (Tree.split
          (Tree.witness (-1 / 16) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 17) false)
                  (Tree.witness (-3 / 64) false))
                (Tree.witness (192 / 19) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 19) false)
                  (Tree.witness (-5 / 96) false))
                (Tree.witness (48 / 5) false)))
            (Tree.witness (48 / 5) false))))
      (Tree.witness (32 / 3) false))
    (Tree.split
      (Tree.split
        (Tree.witness (64 / 5) false)
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.witness (64 / 53) false)))
      (Tree.witness (32 / 3) false)))

private theorem cover2RRLLLRLLRRR : Exterior true false true (⟨(3 / 4), (1), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(3 / 4), (1), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 cover2RRLLLRLLRRRTree (by decide +kernel)


private theorem cover2RRLLLRLLRR : Exterior true false true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 = (⟨(1 / 2), (3 / 4), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 = (⟨(3 / 4), (1), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 (hl.symm ▸ cover2RRLLLRLLRRL) (hr.symm ▸ cover2RRLLLRLLRRR)


private theorem cover2RRLLLRLLR : Exterior true false true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover2RRLLLRLLRL) (hr.symm ▸ cover2RRLLLRLLRR)


private theorem cover2RRLLLRLL : Exterior true false true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover2RRLLLRLLL) (hr.symm ▸ cover2RRLLLRLLR)

private def cover2RRLLLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-149 / 192) true)
    (Tree.split
      (Tree.witness (-187 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-85 / 96) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-51 / 64) true))
                  (Tree.witness (12) false)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-175 / 192) true)
                        (Tree.witness (-1 / 16) false))
                      (Tree.witness (-63 / 64) true))
                    (Tree.witness (-1) true))
                  (Tree.witness (-185 / 192) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (64 / 7) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (192 / 19) false)
                        (Tree.split
                          (Tree.split
                            (Tree.split
                              (Tree.witness (48 / 5) false)
                              (Tree.witness (-1) true))
                            (Tree.witness (-187 / 192) true))
                          (Tree.witness (96 / 11) false)))
                      (Tree.witness (96 / 11) false)))
                  (Tree.witness (192 / 19) false))))
            (Tree.split
              (Tree.witness (-169 / 192) true)
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (96 / 11) false)
                      (Tree.witness (-31 / 32) true))
                    (Tree.witness (-187 / 192) true))
                  (Tree.witness (8) false)))))
          (Tree.split
            (Tree.split
              (Tree.witness (-7 / 8) true)
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (192 / 19) false)
                        (Tree.split
                          (Tree.witness (-1) true)
                          (Tree.split
                            (Tree.split
                              (Tree.split
                                (Tree.split
                                  (Tree.witness (64 / 7) false)
                                  (Tree.split
                                    (Tree.witness (-1) true)
                                    (Tree.witness (-107 / 192) true)))
                                (Tree.witness (96 / 11) false))
                              (Tree.witness (-95 / 96) true))
                            (Tree.witness (48 / 5) false))))
                      (Tree.witness (-47 / 48) true))
                    (Tree.witness (-191 / 192) true))
                  (Tree.witness (192 / 19) false))))
            (Tree.witness (-31 / 32) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 17) false)
            (Tree.split
              (Tree.witness (-43 / 48) true)
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (64 / 7) false))))
          (Tree.split
            (Tree.witness (32 / 3) false)
            (Tree.witness (-1) true))))))

private theorem cover2RRLLLRLR : Exterior true false true (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 cover2RRLLLRLRTree (by decide +kernel)


private theorem cover2RRLLLRL : Exterior true false true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover2RRLLLRLL) (hr.symm ▸ cover2RRLLLRLR)

private def cover2RRLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-23 / 24) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 73) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-55 / 64) true)
                  (Tree.witness (-73 / 96) true))
                (Tree.split
                  (Tree.witness (-91 / 96) true)
                  (Tree.witness (192 / 149) false))))
            (Tree.witness (32) false))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 143) false)
              (Tree.witness (24) false))
            (Tree.witness (48) false))))
      (Tree.split
        (Tree.witness (-1) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 27) false)
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (192 / 157) false)))
              (Tree.split
                (Tree.witness (12) false)
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (192 / 161) false)
                        (Tree.witness (-1) true))
                      (Tree.witness (-1) true))
                    (Tree.witness (-1) true)))))
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 11) false)
                (Tree.witness (-1) true))
              (Tree.witness (32 / 3) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 11) false)
                (Tree.witness (-1) true))
              (Tree.witness (12) false))
            (Tree.witness (192 / 13) false)))))
    (Tree.split
      (Tree.witness (-51 / 64) true)
      (Tree.witness (-91 / 96) true)))

private theorem cover2RRLLLRR : Exterior true false true (⟨(1 / 2), (1), (1 / 2), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (1), (1 / 2), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 cover2RRLLLRRTree (by decide +kernel)


private theorem cover2RRLLLR : Exterior true false true (⟨(1 / 2), (1), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(1 / 2), (1), (0), (1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(1 / 2), (1), (1 / 2), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (1), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover2RRLLLRL) (hr.symm ▸ cover2RRLLLRR)

public theorem cover2RRLLLR_checked : Exterior true false true (⟨(1 / 2), (1), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := cover2RRLLLR
private def cover5LLRRRRRLRLRLRLLLLRLRRLTree : Tree :=
  (Tree.split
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
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (15679283 / 100000000) false))))
          (Tree.witness (15679283 / 100000000) false)))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.split
      (Tree.split
        (Tree.witness (31 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 37) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-96 / 37) true)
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
                  (Tree.witness (-64 / 25) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-50000000 / 18699419) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-50000000 / 18699419) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) true)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (-96 / 37) true)))
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.witness (15679283 / 100000000) false))))))
      (Tree.witness (31 / 192) false)))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 2 cover5LLRRRRRLRLRLRLLLLRLRRLTree (by decide +kernel)

public theorem cover5LLRRRRRLRLRLRLLLLRLRRL_checked : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) := cover5LLRRRRRLRLRLRLLLLRLRRL
private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (24 / 5) true))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (24 / 5) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))))))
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

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLLL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (31 / 64), (63 / 128), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (31 / 64), (63 / 128), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) 3 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLLRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-50000000 / 18699419) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.witness (24 / 5) true)
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-50000000 / 18699419) true)))
            (Tree.split
              (Tree.witness (-8 / 3) true)
              (Tree.split
                (Tree.witness (24 / 5) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-8 / 3) true)
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.witness (-8 / 3) true)
                      (Tree.witness (15679283 / 100000000) false)))))))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.witness (-8 / 3) true)))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLLRLLL : Exterior false true false (⟨(-3 / 16), (-47 / 256), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-47 / 256), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) 1 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLLRLLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLLRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.witness (-50000000 / 18699419) true))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLLRLLRL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-13 / 32), (-103 / 256), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-13 / 32), (-103 / 256), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) 2 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLLRLLRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLLRLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (24 / 5) true)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 73) true)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.witness (25000000 / 5300587) true))))
              (Tree.witness (-192 / 73) true)))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (25000000 / 5300587) true)))))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (24 / 5) true)
              (Tree.witness (15679283 / 100000000) false)))))
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (25000000 / 5300587) true))))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (24 / 5) true)
              (Tree.witness (15679283 / 100000000) false)))))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLLRLLRRL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-103 / 256), (-51 / 128), (63 / 128), (127 / 256), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-103 / 256), (-51 / 128), (63 / 128), (127 / 256), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) 3 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLLRLLRRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLLRLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 73) true)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (24 / 5) true)))
              (Tree.witness (24 / 5) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.split
                (Tree.witness (-192 / 73) true)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (24 / 5) true)))))
          (Tree.witness (-50000000 / 18699419) true)))
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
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
                    (Tree.witness (-192 / 73) true))
                  (Tree.witness (24 / 5) true))))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.witness (-29 / 48) true)))
            (Tree.witness (-8 / 3) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-50000000 / 18699419) true)))
      (Tree.split
        (Tree.witness (-8 / 3) true)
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
                    (Tree.witness (-8 / 3) true))
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 73) true)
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
                    (Tree.witness (-50000000 / 18699419) true))))))))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLLRLLRRRL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-103 / 256), (-51 / 128), (127 / 256), (1 / 2), (35 / 64), (141 / 256), (15 / 64), (31 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-103 / 256), (-51 / 128), (127 / 256), (1 / 2), (35 / 64), (141 / 256), (15 / 64), (31 / 128)⟩ : Box) 4 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLLRLLRRRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLLRLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false))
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
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-8 / 3) true)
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

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLLRLLRRRR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-103 / 256), (-51 / 128), (127 / 256), (1 / 2), (141 / 256), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-103 / 256), (-51 / 128), (127 / 256), (1 / 2), (141 / 256), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) 4 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLLRLLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLLRLLRRR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-103 / 256), (-51 / 128), (127 / 256), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-103 / 256), (-51 / 128), (127 / 256), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) 3 = (⟨(-47 / 256), (-23 / 128), (-103 / 256), (-51 / 128), (127 / 256), (1 / 2), (35 / 64), (141 / 256), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-103 / 256), (-51 / 128), (127 / 256), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) 3 = (⟨(-47 / 256), (-23 / 128), (-103 / 256), (-51 / 128), (127 / 256), (1 / 2), (141 / 256), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-103 / 256), (-51 / 128), (127 / 256), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLLRLLRRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLLRLLRRRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLLRLLRR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-103 / 256), (-51 / 128), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-103 / 256), (-51 / 128), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) 2 = (⟨(-47 / 256), (-23 / 128), (-103 / 256), (-51 / 128), (63 / 128), (127 / 256), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-103 / 256), (-51 / 128), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) 2 = (⟨(-47 / 256), (-23 / 128), (-103 / 256), (-51 / 128), (127 / 256), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-103 / 256), (-51 / 128), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLLRLLRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLLRLLRRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLLRLLR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) 1 = (⟨(-47 / 256), (-23 / 128), (-13 / 32), (-103 / 256), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) 1 = (⟨(-47 / 256), (-23 / 128), (-103 / 256), (-51 / 128), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLLRLLRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLLRLLRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLLRLL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) 0 = (⟨(-3 / 16), (-47 / 256), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) 0 = (⟨(-47 / 256), (-23 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLLRLLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLLRLLR)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLLRLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLLRLR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) 0 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLLRL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLLRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLLRLR)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLLRRTree : Tree :=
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
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-50000000 / 18699419) true)))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-50000000 / 18699419) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-50000000 / 18699419) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-8 / 3) true)
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false)))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLLRR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (71 / 128), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (71 / 128), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) 4 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLLR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) 3 = (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) 3 = (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (71 / 128), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLLRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLLRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) 2 = (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (31 / 64), (63 / 128), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) 2 = (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLLR)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRLTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.split
      (Tree.split
        (Tree.witness (24 / 5) true)
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (31 / 64), (63 / 128), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (31 / 64), (63 / 128), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) 3 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRRLLLTree : Tree :=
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
                (Tree.witness (-8 / 3) true))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-8 / 3) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (24 / 5) true)
                  (Tree.split
                    (Tree.witness (31 / 192) false)
                    (Tree.witness (24 / 5) true)))
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (24 / 5) true)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (25000000 / 5300587) true))))))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-8 / 3) true))
              (Tree.witness (25000000 / 5300587) true))))))
    (Tree.witness (25000000 / 5300587) true))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRRLLL : Exterior false true false (⟨(-3 / 16), (-47 / 256), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-47 / 256), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) 1 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRRLLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRRLLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.split
      (Tree.split
        (Tree.witness (24 / 5) true)
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRRLLRLL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (63 / 128), (127 / 256), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (63 / 128), (127 / 256), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) 3 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRRLLRLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRRLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (24 / 5) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (24 / 5) true)
                (Tree.split
                  (Tree.witness (-8 / 3) true)
                  (Tree.witness (25000000 / 5300587) true))))))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (24 / 5) true)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-29 / 48) true)))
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
                    (Tree.witness (-115 / 192) true))
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRRLLRLRL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (127 / 256), (1 / 2), (35 / 64), (141 / 256), (15 / 64), (31 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (127 / 256), (1 / 2), (35 / 64), (141 / 256), (15 / 64), (31 / 128)⟩ : Box) 4 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRRLLRLRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRRLLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (25000000 / 5300587) true))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-29 / 48) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.witness (24 / 5) true))
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-60607241 / 100000000) true)))))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (-8 / 3) true)
              (Tree.witness (15679283 / 100000000) false)))))
      (Tree.split
        (Tree.witness (24 / 5) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (15679283 / 100000000) false))))))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRRLLRLRRL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (127 / 256), (1 / 2), (141 / 256), (71 / 128), (15 / 64), (61 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (127 / 256), (1 / 2), (141 / 256), (71 / 128), (15 / 64), (61 / 256)⟩ : Box) 0 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRRLLRLRRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRRLLRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (-8 / 3) true)
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-8 / 3) true)
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-8 / 3) true))))
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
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
                  (Tree.witness (24 / 5) true)
                  (Tree.witness (-50000000 / 18699419) true))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (24 / 5) true)))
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
                (Tree.witness (25000000 / 5300587) true))))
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
                  (Tree.witness (-8 / 3) true))
                (Tree.witness (24 / 5) true))))))
      (Tree.witness (24 / 5) true)))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRRLLRLRRR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (127 / 256), (1 / 2), (141 / 256), (71 / 128), (61 / 256), (31 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (127 / 256), (1 / 2), (141 / 256), (71 / 128), (61 / 256), (31 / 128)⟩ : Box) 0 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRRLLRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRRLLRLRR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (127 / 256), (1 / 2), (141 / 256), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (127 / 256), (1 / 2), (141 / 256), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) 4 = (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (127 / 256), (1 / 2), (141 / 256), (71 / 128), (15 / 64), (61 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (127 / 256), (1 / 2), (141 / 256), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) 4 = (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (127 / 256), (1 / 2), (141 / 256), (71 / 128), (61 / 256), (31 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (127 / 256), (1 / 2), (141 / 256), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRRLLRLRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRRLLRLRRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRRLLRLR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (127 / 256), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (127 / 256), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) 3 = (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (127 / 256), (1 / 2), (35 / 64), (141 / 256), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (127 / 256), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) 3 = (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (127 / 256), (1 / 2), (141 / 256), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (127 / 256), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRRLLRLRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRRLLRLRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRRLLRL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) 2 = (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (63 / 128), (127 / 256), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) 2 = (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (127 / 256), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRRLLRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRRLLRLR)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRRLLRRTree : Tree :=
  (Tree.witness (24 / 5) true)

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRRLLRR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) 2 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRRLLR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) 1 = (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) 1 = (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRRLLRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRRLLRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRRLL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) 0 = (⟨(-3 / 16), (-47 / 256), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) 0 = (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRRLLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRRLLR)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRRLRTree : Tree :=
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
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRRLR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) 0 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRRL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRRLR)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRRRLLLLTree : Tree :=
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
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRRRLLLL : Exterior false true false (⟨(-3 / 16), (-47 / 256), (-51 / 128), (-101 / 256), (63 / 128), (127 / 256), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-47 / 256), (-51 / 128), (-101 / 256), (63 / 128), (127 / 256), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) 3 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRRRLLLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRRRLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.witness (24 / 5) true)
          (Tree.witness (-8 / 3) true)))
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
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-50000000 / 18699419) true))
        (Tree.split
          (Tree.split
            (Tree.witness (24 / 5) true)
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-50000000 / 18699419) true))
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.witness (15679283 / 100000000) false)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-8 / 3) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (-50000000 / 18699419) true))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-50000000 / 18699419) true))
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true)))))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRRRLLLRL : Exterior false true false (⟨(-3 / 16), (-47 / 256), (-51 / 128), (-101 / 256), (127 / 256), (1 / 2), (71 / 128), (143 / 256), (15 / 64), (31 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-47 / 256), (-51 / 128), (-101 / 256), (127 / 256), (1 / 2), (71 / 128), (143 / 256), (15 / 64), (31 / 128)⟩ : Box) 4 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRRRLLLRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRRRLLLRRTree : Tree :=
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
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-8 / 3) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-50000000 / 18699419) true))
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-8 / 3) true)
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (15679283 / 100000000) false))))))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRRRLLLRR : Exterior false true false (⟨(-3 / 16), (-47 / 256), (-51 / 128), (-101 / 256), (127 / 256), (1 / 2), (143 / 256), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-47 / 256), (-51 / 128), (-101 / 256), (127 / 256), (1 / 2), (143 / 256), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) 4 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRRRLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRRRLLLR : Exterior false true false (⟨(-3 / 16), (-47 / 256), (-51 / 128), (-101 / 256), (127 / 256), (1 / 2), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-47 / 256), (-51 / 128), (-101 / 256), (127 / 256), (1 / 2), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) 3 = (⟨(-3 / 16), (-47 / 256), (-51 / 128), (-101 / 256), (127 / 256), (1 / 2), (71 / 128), (143 / 256), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-47 / 256), (-51 / 128), (-101 / 256), (127 / 256), (1 / 2), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) 3 = (⟨(-3 / 16), (-47 / 256), (-51 / 128), (-101 / 256), (127 / 256), (1 / 2), (143 / 256), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-47 / 256), (-51 / 128), (-101 / 256), (127 / 256), (1 / 2), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRRRLLLRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRRRLLLRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRRRLLL : Exterior false true false (⟨(-3 / 16), (-47 / 256), (-51 / 128), (-101 / 256), (63 / 128), (1 / 2), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-47 / 256), (-51 / 128), (-101 / 256), (63 / 128), (1 / 2), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) 2 = (⟨(-3 / 16), (-47 / 256), (-51 / 128), (-101 / 256), (63 / 128), (127 / 256), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-47 / 256), (-51 / 128), (-101 / 256), (63 / 128), (1 / 2), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) 2 = (⟨(-3 / 16), (-47 / 256), (-51 / 128), (-101 / 256), (127 / 256), (1 / 2), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-47 / 256), (-51 / 128), (-101 / 256), (63 / 128), (1 / 2), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRRRLLLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRRRLLLR)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRRRLLRTree : Tree :=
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
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (25000000 / 5300587) true))))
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
            (Tree.witness (25000000 / 5300587) true))))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRRRLLR : Exterior false true false (⟨(-3 / 16), (-47 / 256), (-101 / 256), (-25 / 64), (63 / 128), (1 / 2), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-47 / 256), (-101 / 256), (-25 / 64), (63 / 128), (1 / 2), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) 2 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRRRLL : Exterior false true false (⟨(-3 / 16), (-47 / 256), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-47 / 256), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) 1 = (⟨(-3 / 16), (-47 / 256), (-51 / 128), (-101 / 256), (63 / 128), (1 / 2), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-47 / 256), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) 1 = (⟨(-3 / 16), (-47 / 256), (-101 / 256), (-25 / 64), (63 / 128), (1 / 2), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-47 / 256), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRRRLLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRRRLLR)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (24 / 5) true)
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-8 / 3) true)
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.split
                      (Tree.witness (-8 / 3) true)
                      (Tree.split
                        (Tree.witness (-50000000 / 18699419) true)
                        (Tree.split
                          (Tree.witness (25000000 / 5300587) true)
                          (Tree.witness (-50000000 / 18699419) true)))))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) true)
                      (Tree.witness (15679283 / 100000000) false)))))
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
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (15679283 / 100000000) false))))))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (24 / 5) true))
                  (Tree.witness (15679283 / 100000000) false))))))
        (Tree.witness (15679283 / 100000000) false)))
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (24 / 5) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (15679283 / 100000000) false))))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRRRLR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) 1 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRRRL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) 0 = (⟨(-3 / 16), (-47 / 256), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) 0 = (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRRRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRRRLR)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRRRRTree : Tree :=
  (Tree.split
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
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (25000000 / 5300587) true))))
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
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
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (25000000 / 5300587) true)))))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.witness (15679283 / 100000000) false)))))
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRRRR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) 0 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRRR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (71 / 128), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (71 / 128), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (71 / 128), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (71 / 128), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRRRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) 3 = (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) 3 = (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (71 / 128), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) 2 = (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (31 / 64), (63 / 128), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) 2 = (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) 1 = (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) 1 = (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRLR)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRLL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (31 / 64), (63 / 128), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (31 / 64), (63 / 128), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) 3 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRLRLLLLTree : Tree :=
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

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRLRLLLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-13 / 32), (-103 / 256), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-13 / 32), (-103 / 256), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) 2 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRLRLLLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRLRLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (24 / 5) true))
        (Tree.witness (15679283 / 100000000) false)))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRLRLLLRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-103 / 256), (-51 / 128), (63 / 128), (127 / 256), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-103 / 256), (-51 / 128), (63 / 128), (127 / 256), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) 3 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRLRLLLRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRLRLLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRLRLLLRRLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-103 / 256), (-51 / 128), (127 / 256), (1 / 2), (35 / 64), (141 / 256), (15 / 64), (61 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-103 / 256), (-51 / 128), (127 / 256), (1 / 2), (35 / 64), (141 / 256), (15 / 64), (61 / 256)⟩ : Box) 0 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRLRLLLRRLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRLRLLLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.witness (-50000000 / 18699419) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (24 / 5) true)
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 73) true)
              (Tree.split
                (Tree.witness (24 / 5) true)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.witness (-60607241 / 100000000) true)))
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
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (25000000 / 5300587) true)))))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-29 / 48) true)))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-8 / 3) true)))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (24 / 5) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (15679283 / 100000000) false)))))))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRLRLLLRRLRL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-103 / 256), (-51 / 128), (127 / 256), (1 / 2), (35 / 64), (141 / 256), (61 / 256), (31 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-103 / 256), (-51 / 128), (127 / 256), (1 / 2), (35 / 64), (141 / 256), (61 / 256), (31 / 128)⟩ : Box) 1 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRLRLLLRRLRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRLRLLLRRLRRTree : Tree :=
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
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (24 / 5) true)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRLRLLLRRLRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-103 / 256), (-51 / 128), (127 / 256), (1 / 2), (35 / 64), (141 / 256), (61 / 256), (31 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-103 / 256), (-51 / 128), (127 / 256), (1 / 2), (35 / 64), (141 / 256), (61 / 256), (31 / 128)⟩ : Box) 1 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRLRLLLRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRLRLLLRRLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-103 / 256), (-51 / 128), (127 / 256), (1 / 2), (35 / 64), (141 / 256), (61 / 256), (31 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-103 / 256), (-51 / 128), (127 / 256), (1 / 2), (35 / 64), (141 / 256), (61 / 256), (31 / 128)⟩ : Box) 0 = (⟨(-23 / 128), (-91 / 512), (-103 / 256), (-51 / 128), (127 / 256), (1 / 2), (35 / 64), (141 / 256), (61 / 256), (31 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-103 / 256), (-51 / 128), (127 / 256), (1 / 2), (35 / 64), (141 / 256), (61 / 256), (31 / 128)⟩ : Box) 0 = (⟨(-91 / 512), (-45 / 256), (-103 / 256), (-51 / 128), (127 / 256), (1 / 2), (35 / 64), (141 / 256), (61 / 256), (31 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-103 / 256), (-51 / 128), (127 / 256), (1 / 2), (35 / 64), (141 / 256), (61 / 256), (31 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRLRLLLRRLRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRLRLLLRRLRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRLRLLLRRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-103 / 256), (-51 / 128), (127 / 256), (1 / 2), (35 / 64), (141 / 256), (15 / 64), (31 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-103 / 256), (-51 / 128), (127 / 256), (1 / 2), (35 / 64), (141 / 256), (15 / 64), (31 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-103 / 256), (-51 / 128), (127 / 256), (1 / 2), (35 / 64), (141 / 256), (15 / 64), (61 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-103 / 256), (-51 / 128), (127 / 256), (1 / 2), (35 / 64), (141 / 256), (15 / 64), (31 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-103 / 256), (-51 / 128), (127 / 256), (1 / 2), (35 / 64), (141 / 256), (61 / 256), (31 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-103 / 256), (-51 / 128), (127 / 256), (1 / 2), (35 / 64), (141 / 256), (15 / 64), (31 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRLRLLLRRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRLRLLLRRLR)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRLRLLLRRRTree : Tree :=
  (Tree.split
    (Tree.witness (15679283 / 100000000) false)
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-8 / 3) true)))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false))))
      (Tree.witness (15679283 / 100000000) false)))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRLRLLLRRR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-103 / 256), (-51 / 128), (127 / 256), (1 / 2), (141 / 256), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-103 / 256), (-51 / 128), (127 / 256), (1 / 2), (141 / 256), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) 4 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRLRLLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRLRLLLRR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-103 / 256), (-51 / 128), (127 / 256), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-103 / 256), (-51 / 128), (127 / 256), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) 3 = (⟨(-23 / 128), (-45 / 256), (-103 / 256), (-51 / 128), (127 / 256), (1 / 2), (35 / 64), (141 / 256), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-103 / 256), (-51 / 128), (127 / 256), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) 3 = (⟨(-23 / 128), (-45 / 256), (-103 / 256), (-51 / 128), (127 / 256), (1 / 2), (141 / 256), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-103 / 256), (-51 / 128), (127 / 256), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRLRLLLRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRLRLLLRRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRLRLLLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-103 / 256), (-51 / 128), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-103 / 256), (-51 / 128), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) 2 = (⟨(-23 / 128), (-45 / 256), (-103 / 256), (-51 / 128), (63 / 128), (127 / 256), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-103 / 256), (-51 / 128), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) 2 = (⟨(-23 / 128), (-45 / 256), (-103 / 256), (-51 / 128), (127 / 256), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-103 / 256), (-51 / 128), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRLRLLLRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRLRLLLRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRLRLLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) 1 = (⟨(-23 / 128), (-45 / 256), (-13 / 32), (-103 / 256), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) 1 = (⟨(-23 / 128), (-45 / 256), (-103 / 256), (-51 / 128), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRLRLLLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRLRLLLR)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRLRLLRTree : Tree :=
  (Tree.witness (15679283 / 100000000) false)

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRLRLLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) 1 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRLRLL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) 0 = (⟨(-23 / 128), (-45 / 256), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) 0 = (⟨(-45 / 256), (-11 / 64), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRLRLLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRLRLLR)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRLRLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRLRLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) 0 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRLRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (1 / 4)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (1 / 4)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRLRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRLRLR)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (15679283 / 100000000) false)
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRLRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (71 / 128), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (71 / 128), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) 4 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) 3 = (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) 3 = (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (71 / 128), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRLRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRLRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) 2 = (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (31 / 64), (63 / 128), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) 2 = (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRLR)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (24 / 5) true)
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (31 / 64), (63 / 128), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (31 / 64), (63 / 128), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) 3 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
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
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (24 / 5) true)
                    (Tree.split
                      (Tree.witness (-29 / 48) true)
                      (Tree.witness (24 / 5) true))))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.witness (24 / 5) true))))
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
                            (Tree.witness (15679283 / 100000000) false)
                            (Tree.split
                              (Tree.witness (24 / 5) true)
                              (Tree.witness (15679283 / 100000000) false)))
                          (Tree.witness (25000000 / 5300587) true))
                        (Tree.witness (15679283 / 100000000) false)))
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (24 / 5) true)
                    (Tree.witness (15679283 / 100000000) false))))
              (Tree.witness (15679283 / 100000000) false)))))
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (24 / 5) true)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (24 / 5) true)))))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRRRLL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) 0 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRRRLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (24 / 5) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (24 / 5) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (15679283 / 100000000) false))
                      (Tree.witness (25000000 / 5300587) true))))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (25000000 / 5300587) true))))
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
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRRRLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) 0 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRRRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (1 / 4)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (1 / 4)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRRRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRRRLR)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (15679283 / 100000000) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (15679283 / 100000000) false))))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (25000000 / 5300587) true)))))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (15679283 / 100000000) false))))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRRRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (71 / 128), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (71 / 128), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) 4 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) 3 = (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (35 / 64), (71 / 128), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) 3 = (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (71 / 128), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRRRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) 2 = (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (31 / 64), (63 / 128), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) 2 = (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) 1 = (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) 1 = (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) 0 = (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) 0 = (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRRR)

public theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRR_checked : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) := cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLRRR
private def cover5RLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-37 / 96) true)
            (Tree.witness (31 / 192) false))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-91 / 192) true)
            (Tree.split
              (Tree.witness (7 / 32) false)
              (Tree.witness (-47 / 96) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 6) false)
                (Tree.split
                  (Tree.witness (-7 / 16) true)
                  (Tree.split
                    (Tree.witness (-17 / 32) true)
                    (Tree.split
                      (Tree.witness (-5 / 12) true)
                      (Tree.witness (15679283 / 100000000) false)))))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-89 / 192) true)))
            (Tree.witness (15679283 / 100000000) false))))
      (Tree.split
        (Tree.split
          (Tree.witness (-97 / 192) true)
          (Tree.witness (-13 / 32) true))
        (Tree.witness (-11 / 24) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-29 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-103 / 192) true)
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-13 / 24) true))
                (Tree.witness (-107 / 192) true)))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-101 / 192) true))
                (Tree.witness (-107 / 192) true))))
          (Tree.witness (25 / 192) false))
        (Tree.split
          (Tree.witness (-107 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (31 / 192) false)
                (Tree.witness (-95 / 192) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-101 / 192) true)
                    (Tree.split
                      (Tree.witness (32 / 3) true)
                      (Tree.witness (15679283 / 100000000) false)))
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.split
                      (Tree.witness (64 / 7) true)
                      (Tree.witness (15679283 / 100000000) false))))
                (Tree.witness (-33 / 64) true)))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-60607241 / 100000000) true)))))))
      (Tree.split
        (Tree.split
          (Tree.witness (-55 / 96) true)
          (Tree.split
            (Tree.witness (-23 / 48) true)
            (Tree.witness (5 / 96) false)))
        (Tree.witness (-35 / 64) true))))

private theorem cover5RLRLLL : Exterior false true false (⟨(0), (1 / 2), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 2), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 cover5RLRLLLTree (by decide +kernel)

private def cover5RLRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-192 / 119) true))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.witness (-192 / 113) true)
        (Tree.witness (15679283 / 100000000) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-85 / 192) true)
          (Tree.split
            (Tree.witness (-192 / 113) true)
            (Tree.split
              (Tree.witness (-192 / 109) true)
              (Tree.witness (-33 / 64) true))))
        (Tree.witness (17 / 192) false))
      (Tree.split
        (Tree.witness (-25 / 48) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-2) true)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-49 / 96) true)))
          (Tree.witness (-2) true)))))

private theorem cover5RLRLLRL : Exterior false true false (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false true false (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 cover5RLRLLRLTree (by decide +kernel)

private def cover5RLRLLRRTree : Tree :=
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
                  (Tree.witness (-103 / 192) true)
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-109 / 192) true))))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-64 / 41) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (-9 / 16) true)
                  (Tree.witness (1 / 24) false))))))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 6) false)
                (Tree.witness (-19 / 32) true))
              (Tree.witness (-37 / 64) true))
            (Tree.witness (-109 / 192) true))
          (Tree.witness (-192 / 113) true))
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (15679283 / 100000000) false)))))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (31 / 192) false)
                    (Tree.witness (-64 / 35) true))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.split
                (Tree.witness (13 / 192) false)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (13 / 192) false))))))))
    (Tree.split
      (Tree.split
        (Tree.witness (-1 / 2) true)
        (Tree.witness (5 / 192) false))
      (Tree.split
        (Tree.witness (-115 / 192) true)
        (Tree.split
          (Tree.witness (-95 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (11 / 192) false)
                (Tree.witness (-96 / 49) true))
              (Tree.witness (-49 / 96) true))
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 32) false)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-19 / 32) true)))))))

private theorem cover5RLRLLRR : Exterior false true false (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false true false (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 cover5RLRLLRRTree (by decide +kernel)


private theorem cover5RLRLLR : Exterior false true false (⟨(1 / 2), (1), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(1 / 2), (1), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover5RLRLLRL) (hr.symm ▸ cover5RLRLLRR)


private theorem cover5RLRLL : Exterior false true false (⟨(0), (1), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(0), (1 / 2), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(1 / 2), (1), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover5RLRLLL) (hr.symm ▸ cover5RLRLLR)

private def cover5RLRLRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-49 / 192) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (-1638027 / 6250000) true)))
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-59 / 192) true))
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
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (-1638027 / 6250000) true)))
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (-1638027 / 6250000) true)))
                      (Tree.witness (15679283 / 100000000) false)))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-83 / 192) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (17 / 192) false)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (-1638027 / 6250000) true)))
                      (Tree.witness (-19 / 64) true))
                    (Tree.split
                      (Tree.witness (48 / 23) false)
                      (Tree.witness (-5 / 16) true))))))
            (Tree.split
              (Tree.witness (-3 / 8) true)
              (Tree.split
                (Tree.witness (19 / 192) false)
                (Tree.witness (-17 / 48) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-61 / 192) true)
                    (Tree.witness (3 / 32) false))
                  (Tree.witness (1 / 12) false))))
            (Tree.witness (5 / 64) false))))
      (Tree.witness (-23 / 64) true)))

private theorem cover5RLRLRLLL : Exterior false true false (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 cover5RLRLRLLLTree (by decide +kernel)

private def cover5RLRLRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (-13 / 32) true)
    (Tree.split
      (Tree.split
        (Tree.witness (-11 / 24) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-7 / 16) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-23 / 48) true)
                  (Tree.witness (17 / 192) false))
                (Tree.witness (-85 / 192) true)))
            (Tree.witness (-11 / 24) true))
          (Tree.witness (-11 / 24) true)))
      (Tree.witness (-11 / 24) true)))

private theorem cover5RLRLRLLR : Exterior false true false (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) 3 cover5RLRLRLLRTree (by decide +kernel)


private theorem cover5RLRLRLL : Exterior false true false (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover5RLRLRLLL) (hr.symm ▸ cover5RLRLRLLR)

private def cover5RLRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (11 / 192) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (17 / 192) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (24 / 11) false)
                        (Tree.witness (15679283 / 100000000) false))
                      (Tree.split
                        (Tree.witness (8) true)
                        (Tree.witness (-15 / 32) true)))
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (96 / 47) false)))
              (Tree.witness (-11 / 24) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (19 / 192) false)
                  (Tree.witness (11 / 192) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (8) true)
                    (Tree.split
                      (Tree.witness (5 / 48) false)
                      (Tree.witness (8) true)))
                  (Tree.witness (64 / 31) false)))
              (Tree.split
                (Tree.witness (-43 / 96) true)
                (Tree.witness (-31 / 64) true))))
          (Tree.witness (3 / 32) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (96 / 49) false))
              (Tree.witness (-91 / 192) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (32 / 17) false))
              (Tree.witness (-11 / 24) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-35 / 96) true)
                (Tree.witness (192 / 97) false))
              (Tree.witness (-43 / 96) true))))))
    (Tree.split
      (Tree.witness (-77 / 192) true)
      (Tree.split
        (Tree.witness (-23 / 48) true)
        (Tree.witness (-47 / 96) true))))

private theorem cover5RLRLRLR : Exterior false true false (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 cover5RLRLRLRTree (by decide +kernel)


private theorem cover5RLRLRL : Exterior false true false (⟨(0), (1 / 2), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 2), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover5RLRLRLL) (hr.symm ▸ cover5RLRLRLR)

private def cover5RLRLRRLLTree : Tree :=
  (Tree.split
    (Tree.witness (3 / 64) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (7 / 96) false)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 91) false)
                      (Tree.witness (7 / 96) false))
                    (Tree.witness (3 / 32) false))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (24 / 11) false)
                      (Tree.witness (13 / 192) false))
                    (Tree.witness (1 / 12) false)))))
            (Tree.witness (5 / 64) false))
          (Tree.witness (17 / 192) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (7 / 96) false)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (32 / 15) false)))
            (Tree.witness (5 / 64) false))
          (Tree.witness (17 / 192) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-31 / 96) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (48 / 23) false)
                      (Tree.witness (-21 / 64) true))
                    (Tree.split
                      (Tree.witness (32 / 15) false)
                      (Tree.witness (-11 / 32) true))))
                (Tree.witness (-23 / 64) true)))
            (Tree.witness (-71 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-21 / 64) true)
                  (Tree.witness (48 / 23) false))
                (Tree.witness (-73 / 192) true)))
            (Tree.witness (-25 / 64) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 89) false)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (192 / 95) false)))
                    (Tree.witness (48 / 23) false))
                  (Tree.witness (192 / 91) false))
                (Tree.split
                  (Tree.witness (-21 / 64) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (187 / 192) true)
                      (Tree.witness (-67 / 192) true))
                    (Tree.witness (96 / 47) false)))))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (1 / 32) false)
                (Tree.witness (-73 / 192) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-1 / 3) true)
              (Tree.witness (96 / 47) false))
            (Tree.witness (1 / 192) false))))))

private theorem cover5RLRLRRLL : Exterior false true false (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 cover5RLRLRRLLTree (by decide +kernel)

private def cover5RLRLRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (1 / 96) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (7 / 96) false)
            (Tree.split
              (Tree.witness (-27 / 64) true)
              (Tree.split
                (Tree.witness (-64 / 31) true)
                (Tree.witness (7 / 192) false))))
          (Tree.witness (5 / 96) false))
        (Tree.split
          (Tree.split
            (Tree.witness (13 / 192) false)
            (Tree.split
              (Tree.witness (1 / 64) false)
              (Tree.witness (-50000000 / 18699419) true)))
          (Tree.witness (7 / 192) false)))
      (Tree.witness (1 / 64) false)))

private theorem cover5RLRLRRLR : Exterior false true false (⟨(1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) 3 cover5RLRLRRLRTree (by decide +kernel)


private theorem cover5RLRLRRL : Exterior false true false (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover5RLRLRRLL) (hr.symm ▸ cover5RLRLRRLR)

private def cover5RLRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (1 / 48) false)
      (Tree.split
        (Tree.witness (7 / 96) false)
        (Tree.witness (1 / 24) false)))
    (Tree.witness (5 / 192) false))

private theorem cover5RLRLRRR : Exterior false true false (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 cover5RLRLRRRTree (by decide +kernel)


private theorem cover5RLRLRR : Exterior false true false (⟨(1 / 2), (1), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(1 / 2), (1), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover5RLRLRRL) (hr.symm ▸ cover5RLRLRRR)


private theorem cover5RLRLR : Exterior false true false (⟨(0), (1), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(0), (1 / 2), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(1 / 2), (1), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover5RLRLRL) (hr.symm ▸ cover5RLRLRR)


private theorem cover5RLRL : Exterior false true false (⟨(0), (1), (-1), (0), (0), (1), (-1), (0), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (0), (1), (-1), (0), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (0), (1), (-1), (0), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1), (-1), (0), (0), (1), (-1), (0), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover5RLRLL) (hr.symm ▸ cover5RLRLR)

public theorem cover5RLRL_checked : Exterior false true false (⟨(0), (1), (-1), (0), (0), (1), (-1), (0), (-1), (1)⟩ : Box) := cover5RLRL

end CFM.Six.PhaseCover
