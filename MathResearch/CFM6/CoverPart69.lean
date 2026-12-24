module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover2RRLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (175 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.witness (191 / 192) false)
            (Tree.split
              (Tree.witness (61 / 64) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-11 / 24) true)
                  (Tree.split
                    (Tree.witness (-31 / 64) true)
                    (Tree.split
                      (Tree.witness (23 / 24) false)
                      (Tree.split
                        (Tree.witness (15 / 16) false)
                        (Tree.witness (-23 / 48) true)))))
                (Tree.witness (-49 / 96) true))))
          (Tree.witness (91 / 96) false)))
      (Tree.witness (167 / 192) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-31 / 64) true)
        (Tree.split
          (Tree.witness (-47 / 96) true)
          (Tree.split
            (Tree.witness (-11 / 24) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-11 / 24) true)
                (Tree.witness (-49 / 96) true))
              (Tree.witness (-49 / 96) true)))))
      (Tree.witness (57 / 64) false)))

private theorem cover2RRLRRLRL : Exterior true false true (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 3 cover2RRLRRLRLTree (by decide +kernel)

private def cover2RRLRRLRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (15 / 16) false)
      (Tree.split
        (Tree.split
          (Tree.witness (55 / 64) false)
          (Tree.split
            (Tree.witness (-1 / 2) true)
            (Tree.witness (43 / 48) false)))
        (Tree.witness (-53 / 96) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (89 / 96) false)
              (Tree.witness (-192 / 89) false))
            (Tree.witness (23 / 24) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (24 / 23) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (23 / 24) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (185 / 192) false)
                        (Tree.witness (-32 / 15) false))
                      (Tree.split
                        (Tree.witness (89 / 96) false)
                        (Tree.witness (-192 / 89) false))))
                  (Tree.witness (175 / 192) false)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-48 / 23) false)
                  (Tree.witness (64 / 63) false))
                (Tree.witness (-64 / 29) false)))
            (Tree.split
              (Tree.witness (61 / 64) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (61 / 64) false))
                (Tree.split
                  (Tree.witness (-48 / 47) true)
                  (Tree.witness (181 / 192) false))))))
        (Tree.witness (89 / 96) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 27) false)
            (Tree.split
              (Tree.witness (163 / 192) false)
              (Tree.witness (-192 / 85) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-16 / 7) false)
                  (Tree.witness (-35 / 64) true))
                (Tree.witness (-1 / 2) true))
              (Tree.witness (-192 / 85) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (57 / 64) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (175 / 192) false)
                        (Tree.witness (-96 / 43) false))
                      (Tree.split
                        (Tree.witness (169 / 192) false)
                        (Tree.witness (-192 / 181) true))))
                  (Tree.witness (167 / 192) false))
                (Tree.split
                  (Tree.witness (-32 / 13) false)
                  (Tree.witness (-97 / 192) true)))
              (Tree.witness (-192 / 83) false))))
        (Tree.split
          (Tree.witness (163 / 192) false)
          (Tree.split
            (Tree.witness (-19 / 32) true)
            (Tree.witness (83 / 96) false))))))

private theorem cover2RRLRRLRRLLLL : Exterior true false true (⟨(0), (1 / 4), (1 / 2), (3 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 4), (1 / 2), (3 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 cover2RRLRRLRRLLLLTree (by decide +kernel)

private def cover2RRLRRLRRLLLRTree : Tree :=
  (Tree.split
    (Tree.witness (57 / 64) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (89 / 96) false)
          (Tree.split
            (Tree.split
              (Tree.witness (89 / 96) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (89 / 96) false))
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (29 / 32) false))))
            (Tree.split
              (Tree.witness (175 / 192) false)
              (Tree.split
                (Tree.witness (64 / 29) true)
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (169 / 192) false))))))
        (Tree.witness (169 / 192) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (13 / 16) false)
              (Tree.witness (-192 / 83) false))
            (Tree.witness (53 / 64) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (43 / 48) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (79 / 96) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (163 / 192) false)
                        (Tree.witness (-32 / 29) true))
                      (Tree.witness (-8 / 7) true)))
                  (Tree.witness (79 / 96) false)))
              (Tree.witness (-12 / 5) false))
            (Tree.split
              (Tree.witness (41 / 48) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-48 / 47) true)
                  (Tree.witness (55 / 64) false))
                (Tree.witness (-192 / 77) false)))))
        (Tree.witness (161 / 192) false))))

private theorem cover2RRLRRLRRLLLR : Exterior true false true (⟨(0), (1 / 4), (3 / 4), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 4), (3 / 4), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 cover2RRLRRLRRLLLRTree (by decide +kernel)


private theorem cover2RRLRRLRRLLL : Exterior true false true (⟨(0), (1 / 4), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 = (⟨(0), (1 / 4), (1 / 2), (3 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 = (⟨(0), (1 / 4), (3 / 4), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover2RRLRRLRRLLLL) (hr.symm ▸ cover2RRLRRLRRLLLR)

private def cover2RRLRRLRRLLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (91 / 96) false)
          (Tree.split
            (Tree.witness (63 / 64) false)
            (Tree.split
              (Tree.split
                (Tree.witness (185 / 192) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (31 / 32) false)
                    (Tree.split
                      (Tree.witness (24 / 23) false)
                      (Tree.split
                        (Tree.witness (-1) true)
                        (Tree.witness (-53 / 96) true))))
                  (Tree.witness (1) false)))
              (Tree.witness (-9 / 16) true))))
        (Tree.witness (61 / 64) false))
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 61) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (47 / 48) false)
                    (Tree.witness (-1) true))
                  (Tree.witness (-1) true))
                (Tree.witness (-1) true))
              (Tree.witness (23 / 24) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (95 / 96) false)
                      (Tree.split
                        (Tree.witness (-1) true)
                        (Tree.witness (-35 / 64) true)))
                    (Tree.witness (-48 / 47) true))
                  (Tree.witness (-192 / 185) true))
                (Tree.witness (-48 / 47) true))
              (Tree.witness (185 / 192) false))))
        (Tree.split
          (Tree.witness (61 / 64) false)
          (Tree.split
            (Tree.witness (96 / 91) false)
            (Tree.split
              (Tree.witness (-96 / 95) true)
              (Tree.witness (59 / 64) false))))))
    (Tree.witness (59 / 64) false))

private theorem cover2RRLRRLRRLLRLLL : Exterior true false true (⟨(1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 2)⟩ : Box) 4 cover2RRLRRLRRLLRLLLTree (by decide +kernel)

private def cover2RRLRRLRRLLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-97 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-101 / 192) true)
                  (Tree.split
                    (Tree.witness (-49 / 96) true)
                    (Tree.split
                      (Tree.witness (91 / 96) false)
                      (Tree.witness (-33 / 64) true))))
                (Tree.split
                  (Tree.witness (-33 / 64) true)
                  (Tree.split
                    (Tree.witness (-47 / 96) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1) true)
                        (Tree.witness (-25 / 48) true))
                      (Tree.witness (-1 / 2) true)))))
              (Tree.witness (-109 / 192) true))
            (Tree.witness (-25 / 48) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (175 / 192) false)
            (Tree.witness (-95 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (89 / 96) false)
                (Tree.witness (-64 / 57) true))
              (Tree.witness (169 / 192) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-23 / 48) true)
                (Tree.split
                  (Tree.witness (-95 / 192) true)
                  (Tree.witness (-48 / 43) true)))
              (Tree.witness (-17 / 32) true)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-31 / 64) true)
                (Tree.split
                  (Tree.witness (-1 / 2) true)
                  (Tree.witness (-64 / 59) true)))
              (Tree.witness (-13 / 24) true))
            (Tree.witness (-33 / 64) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-49 / 96) true)
                    (Tree.witness (-192 / 175) true))
                  (Tree.witness (-64 / 59) true))
                (Tree.witness (-192 / 179) true))
              (Tree.witness (-101 / 192) true))
            (Tree.witness (-23 / 48) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 175) true)
              (Tree.witness (43 / 48) false))
            (Tree.split
              (Tree.witness (-96 / 85) true)
              (Tree.witness (-25 / 48) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 91) true)
              (Tree.witness (181 / 192) false))
            (Tree.split
              (Tree.witness (-192 / 175) true)
              (Tree.split
                (Tree.witness (-33 / 64) true)
                (Tree.split
                  (Tree.witness (-17 / 32) true)
                  (Tree.witness (-192 / 169) true))))))))
    (Tree.witness (-35 / 64) true))

private theorem cover2RRLRRLRRLLRLLR : Exterior true false true (⟨(1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) 4 cover2RRLRRLRRLLRLLRTree (by decide +kernel)


private theorem cover2RRLRRLRRLLRLL : Exterior true false true (⟨(1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 = (⟨(1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 = (⟨(1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover2RRLRRLRRLLRLLL) (hr.symm ▸ cover2RRLRRLRRLLRLLR)

private def cover2RRLRRLRRLLRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (191 / 192) false)
                  (Tree.witness (-1) true))
                (Tree.witness (-1) true))
              (Tree.witness (-1) true))
            (Tree.witness (187 / 192) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1) true)
                      (Tree.witness (-53 / 96) true))
                    (Tree.split
                      (Tree.witness (-1) true)
                      (Tree.witness (-53 / 96) true)))
                  (Tree.witness (-96 / 95) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (31 / 32) false)
                    (Tree.split
                      (Tree.witness (-1) true)
                      (Tree.witness (59 / 64) false)))
                  (Tree.witness (-1) true)))
              (Tree.witness (-64 / 63) true))
            (Tree.split
              (Tree.witness (181 / 192) false)
              (Tree.split
                (Tree.witness (-113 / 192) true)
                (Tree.witness (23 / 24) false)))))
        (Tree.split
          (Tree.witness (-23 / 24) true)
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.split
              (Tree.witness (-192 / 83) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (-192 / 83) false))
                  (Tree.witness (-1) true))
                (Tree.witness (-1) true))))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.witness (181 / 192) false))
          (Tree.split
            (Tree.witness (-96 / 95) true)
            (Tree.witness (89 / 96) false)))
        (Tree.witness (-32 / 31) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (47 / 48) false))
              (Tree.witness (-1) true)))
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-55 / 96) true)
                (Tree.split
                  (Tree.witness (91 / 96) false)
                  (Tree.witness (-1) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-109 / 192) true)
                  (Tree.witness (-1) true))
                (Tree.witness (-48 / 47) true)))))
        (Tree.witness (-1) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.witness (-192 / 181) true))
        (Tree.witness (-1) true))))

private theorem cover2RRLRRLRRLLRLRLL : Exterior true false true (⟨(1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 4), (0), (0), (1 / 4), (0), (1 / 4)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 4), (0), (0), (1 / 4), (0), (1 / 4)⟩ : Box) 0 cover2RRLRRLRRLLRLRLLTree (by decide +kernel)

private def cover2RRLRRLRRLLRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.witness (181 / 192) false))
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.witness (89 / 96) false)
        (Tree.split
          (Tree.witness (-23 / 24) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1) true))
                (Tree.witness (-1) true))
              (Tree.witness (-1) true))
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover2RRLRRLRRLLRLRLR : Exterior true false true (⟨(1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 4), (0), (0), (1 / 4), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 4), (0), (0), (1 / 4), (1 / 4), (1 / 2)⟩ : Box) 0 cover2RRLRRLRRLLRLRLRTree (by decide +kernel)


private theorem cover2RRLRRLRRLLRLRL : Exterior true false true (⟨(1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 4), (0), (0), (1 / 4), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 4), (0), (0), (1 / 4), (0), (1 / 2)⟩ : Box) 4 = (⟨(1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 4), (0), (0), (1 / 4), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 4), (0), (0), (1 / 4), (0), (1 / 2)⟩ : Box) 4 = (⟨(1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 4), (0), (0), (1 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 4), (0), (0), (1 / 4), (0), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover2RRLRRLRRLLRLRLL) (hr.symm ▸ cover2RRLRRLRRLLRLRLR)

private def cover2RRLRRLRRLLRLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1 / 2) true)
                (Tree.witness (-64 / 29) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (-97 / 192) true))
                  (Tree.witness (-31 / 64) true))
                (Tree.witness (-96 / 91) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (-35 / 64) true))
                  (Tree.witness (-33 / 64) true))
                (Tree.witness (-48 / 47) true))
              (Tree.witness (-64 / 61) true)))
          (Tree.split
            (Tree.witness (-35 / 64) true)
            (Tree.split
              (Tree.witness (-7 / 12) true)
              (Tree.split
                (Tree.witness (-9 / 16) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-48 / 47) true)
                    (Tree.witness (-29 / 48) true))
                  (Tree.witness (-53 / 96) true))))))
        (Tree.split
          (Tree.split
            (Tree.witness (-23 / 48) true)
            (Tree.split
              (Tree.witness (-49 / 96) true)
              (Tree.split
                (Tree.witness (-97 / 192) true)
                (Tree.witness (-192 / 181) true))))
          (Tree.witness (-9 / 16) true)))
      (Tree.witness (-64 / 27) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 175) true)
          (Tree.split
            (Tree.witness (173 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (173 / 192) false)
                (Tree.split
                  (Tree.witness (181 / 192) false)
                  (Tree.split
                    (Tree.witness (-192 / 187) true)
                    (Tree.witness (-109 / 192) true))))
              (Tree.witness (89 / 96) false))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-23 / 48) true)
                (Tree.witness (-12 / 11) true))
              (Tree.witness (-48 / 43) true))
            (Tree.witness (-96 / 89) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-13 / 24) true)
              (Tree.witness (43 / 48) false))
            (Tree.split
              (Tree.witness (-101 / 192) true)
              (Tree.split
                (Tree.witness (-49 / 96) true)
                (Tree.split
                  (Tree.witness (-96 / 85) true)
                  (Tree.witness (-33 / 64) true)))))))
      (Tree.split
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.split
            (Tree.witness (-96 / 41) false)
            (Tree.witness (-32 / 31) true)))
        (Tree.witness (-192 / 79) false))))

private theorem cover2RRLRRLRRLLRLRRLL : Exterior true false true (⟨(1 / 4), (3 / 8), (1 / 2), (3 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (3 / 8), (1 / 2), (3 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 1 cover2RRLRRLRRLLRLRRLLTree (by decide +kernel)

private def cover2RRLRRLRRLLRLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-32 / 31) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-55 / 96) true)
              (Tree.split
                (Tree.witness (-17 / 32) true)
                (Tree.split
                  (Tree.witness (-64 / 61) true)
                  (Tree.split
                    (Tree.witness (-192 / 191) true)
                    (Tree.witness (-19 / 32) true)))))
            (Tree.split
              (Tree.split
                (Tree.witness (-109 / 192) true)
                (Tree.witness (-64 / 59) true))
              (Tree.witness (-32 / 29) true))))
        (Tree.split
          (Tree.witness (-32 / 29) true)
          (Tree.witness (-33 / 64) true)))
      (Tree.split
        (Tree.witness (-96 / 91) true)
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.split
            (Tree.witness (-192 / 79) false)
            (Tree.witness (-192 / 179) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (179 / 192) false)
                  (Tree.split
                    (Tree.witness (-32 / 31) true)
                    (Tree.witness (-109 / 192) true)))
                (Tree.witness (-24 / 23) true))
              (Tree.witness (-96 / 89) true))
            (Tree.witness (-96 / 91) true)))
        (Tree.split
          (Tree.witness (-192 / 185) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-103 / 192) true)
                (Tree.witness (-48 / 43) true))
              (Tree.witness (-96 / 85) true))
            (Tree.witness (-192 / 173) true))))
      (Tree.witness (-64 / 61) true)))

private theorem cover2RRLRRLRRLLRLRRLR : Exterior true false true (⟨(3 / 8), (1 / 2), (1 / 2), (3 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) :=
  check_sound true false true (⟨(3 / 8), (1 / 2), (1 / 2), (3 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 1 cover2RRLRRLRRLLRLRRLRTree (by decide +kernel)


private theorem cover2RRLRRLRRLLRLRRL : Exterior true false true (⟨(1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 0 = (⟨(1 / 4), (3 / 8), (1 / 2), (3 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 0 = (⟨(3 / 8), (1 / 2), (1 / 2), (3 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover2RRLRRLRRLLRLRRLL) (hr.symm ▸ cover2RRLRRLRRLLRLRRLR)

private def cover2RRLRRLRRLLRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.witness (-37 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (57 / 64) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-192 / 79) false))
                (Tree.witness (175 / 192) false)))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) false)
              (Tree.split
                (Tree.witness (-7 / 12) true)
                (Tree.split
                  (Tree.witness (-109 / 192) true)
                  (Tree.witness (-50000000 / 18699419) false))))
            (Tree.witness (-60607241 / 100000000) true)))))
    (Tree.split
      (Tree.witness (-7 / 12) true)
      (Tree.split
        (Tree.split
          (Tree.witness (11 / 12) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-37 / 64) true)
              (Tree.split
                (Tree.witness (-115 / 192) true)
                (Tree.split
                  (Tree.witness (-55 / 96) true)
                  (Tree.split
                    (Tree.witness (173 / 192) false)
                    (Tree.witness (-55 / 96) true)))))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-115 / 192) true)
                  (Tree.witness (-192 / 187) true))
                (Tree.split
                  (Tree.witness (173 / 192) false)
                  (Tree.witness (-1) true)))
              (Tree.witness (-16 / 15) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-115 / 192) true)
                  (Tree.witness (-50000000 / 18699419) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (59 / 64) false)
                    (Tree.witness (-109 / 192) true))
                  (Tree.witness (-50000000 / 18699419) false)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-37 / 64) true)
                  (Tree.witness (-192 / 181) true))
                (Tree.witness (-32 / 29) true)))
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover2RRLRRLRRLLRLRRR : Exterior true false true (⟨(1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) 0 cover2RRLRRLRRLLRLRRRTree (by decide +kernel)


private theorem cover2RRLRRLRRLLRLRR : Exterior true false true (⟨(1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) 4 = (⟨(1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) 4 = (⟨(1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover2RRLRRLRRLLRLRRL) (hr.symm ▸ cover2RRLRRLRRLLRLRRR)


private theorem cover2RRLRRLRRLLRLR : Exterior true false true (⟨(1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 4), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 4), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 = (⟨(1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 4), (0), (0), (1 / 4), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 4), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 = (⟨(1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 4), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover2RRLRRLRRLLRLRL) (hr.symm ▸ cover2RRLRRLRRLLRLRR)


private theorem cover2RRLRRLRRLLRL : Exterior true false true (⟨(1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 = (⟨(1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 = (⟨(1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 4), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover2RRLRRLRRLLRLL) (hr.symm ▸ cover2RRLRRLRRLLRLR)

private def cover2RRLRRLRRLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (179 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.witness (15 / 16) false)
            (Tree.split
              (Tree.witness (187 / 192) false)
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (29 / 32) false))))
          (Tree.witness (187 / 192) false)))
      (Tree.witness (85 / 96) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (85 / 96) false)
            (Tree.split
              (Tree.witness (89 / 96) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (57 / 64) false)
                  (Tree.witness (-192 / 175) true))
                (Tree.witness (163 / 192) false))))
          (Tree.split
            (Tree.witness (55 / 64) false)
            (Tree.split
              (Tree.witness (169 / 192) false)
              (Tree.split
                (Tree.witness (-192 / 173) true)
                (Tree.witness (53 / 64) false)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (181 / 192) false)
              (Tree.split
                (Tree.witness (-12 / 11) true)
                (Tree.witness (169 / 192) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 187) true)
                (Tree.witness (43 / 48) false))
              (Tree.witness (-64 / 55) true)))
          (Tree.witness (-8 / 7) true)))
      (Tree.witness (41 / 48) false)))

private theorem cover2RRLRRLRRLLRRL : Exterior true false true (⟨(1 / 4), (1 / 2), (3 / 4), (1), (-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (1 / 2), (3 / 4), (1), (-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 cover2RRLRRLRRLLRRLTree (by decide +kernel)

private def cover2RRLRRLRRLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 29) true)
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (29 / 32) false)))
            (Tree.witness (-1) true))
          (Tree.split
            (Tree.witness (192 / 89) true)
            (Tree.witness (-1) true)))
        (Tree.witness (-1) true))
      (Tree.split
        (Tree.witness (11 / 12) false)
        (Tree.split
          (Tree.split
            (Tree.witness (175 / 192) false)
            (Tree.split
              (Tree.witness (-95 / 96) true)
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (-127 / 192) true))))
          (Tree.witness (181 / 192) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-32 / 31) true)
                (Tree.witness (43 / 48) false))
              (Tree.split
                (Tree.witness (-64 / 59) true)
                (Tree.split
                  (Tree.witness (55 / 64) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (167 / 192) false)
                      (Tree.witness (-192 / 173) true))
                    (Tree.witness (-192 / 169) true)))))
            (Tree.witness (-96 / 85) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 63) true)
                (Tree.witness (167 / 192) false))
              (Tree.split
                (Tree.witness (-192 / 181) true)
                (Tree.witness (83 / 96) false)))
            (Tree.witness (-96 / 89) true)))
        (Tree.witness (-192 / 175) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (27 / 32) false)
            (Tree.split
              (Tree.witness (85 / 96) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (163 / 192) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (41 / 48) false)
                      (Tree.witness (-50000000 / 18699419) false))
                    (Tree.witness (169 / 192) false)))
                (Tree.witness (53 / 64) false))))
          (Tree.witness (83 / 96) false))
        (Tree.split
          (Tree.split
            (Tree.witness (57 / 64) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-16 / 15) true)
                (Tree.witness (7 / 8) false))
              (Tree.split
                (Tree.witness (-96 / 83) true)
                (Tree.witness (169 / 192) false))))
          (Tree.split
            (Tree.witness (55 / 64) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 187) true)
                (Tree.witness (41 / 48) false))
              (Tree.split
                (Tree.witness (-64 / 59) true)
                (Tree.witness (27 / 32) false))))))))

private theorem cover2RRLRRLRRLLRRR : Exterior true false true (⟨(1 / 4), (1 / 2), (3 / 4), (1), (-1 / 4), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (1 / 2), (3 / 4), (1), (-1 / 4), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 cover2RRLRRLRRLLRRRTree (by decide +kernel)


private theorem cover2RRLRRLRRLLRR : Exterior true false true (⟨(1 / 4), (1 / 2), (3 / 4), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (3 / 4), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 = (⟨(1 / 4), (1 / 2), (3 / 4), (1), (-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (3 / 4), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 = (⟨(1 / 4), (1 / 2), (3 / 4), (1), (-1 / 4), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 4), (1 / 2), (3 / 4), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover2RRLRRLRRLLRRL) (hr.symm ▸ cover2RRLRRLRRLLRRR)


private theorem cover2RRLRRLRRLLR : Exterior true false true (⟨(1 / 4), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 = (⟨(1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 = (⟨(1 / 4), (1 / 2), (3 / 4), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 4), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover2RRLRRLRRLLRL) (hr.symm ▸ cover2RRLRRLRRLLRR)


private theorem cover2RRLRRLRRLL : Exterior true false true (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(0), (1 / 4), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover2RRLRRLRRLLL) (hr.symm ▸ cover2RRLRRLRRLLR)

private def cover2RRLRRLRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (55 / 64) false)
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.witness (7 / 8) false)))

private theorem cover2RRLRRLRRLR : Exterior true false true (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 0 cover2RRLRRLRRLRTree (by decide +kernel)


private theorem cover2RRLRRLRRL : Exterior true false true (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover2RRLRRLRRLL) (hr.symm ▸ cover2RRLRRLRRLR)

private def cover2RRLRRLRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-33 / 64) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 25) false)
            (Tree.split
              (Tree.witness (-47 / 96) true)
              (Tree.split
                (Tree.witness (-1 / 2) true)
                (Tree.witness (-50000000 / 18699419) false))))
          (Tree.witness (-13 / 24) true))
        (Tree.witness (-25 / 48) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-11 / 24) true)
          (Tree.witness (-17 / 32) true))
        (Tree.witness (-25 / 48) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (145 / 192) false)
                (Tree.witness (-50000000 / 18699419) false))
              (Tree.witness (71 / 96) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (77 / 96) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-1 / 2) true)
                          (Tree.witness (-12 / 5) false))
                        (Tree.split
                          (Tree.witness (-91 / 192) true)
                          (Tree.witness (-8 / 7) true))))
                    (Tree.witness (-97 / 192) true))
                  (Tree.witness (-97 / 192) true))
                (Tree.witness (-50000000 / 18699419) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (155 / 192) false)
                  (Tree.witness (-29 / 64) true))
                (Tree.witness (-64 / 25) false))))
          (Tree.witness (79 / 96) false))
        (Tree.split
          (Tree.split
            (Tree.witness (47 / 64) false)
            (Tree.split
              (Tree.witness (-95 / 192) true)
              (Tree.split
                (Tree.witness (-49 / 96) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (133 / 192) false)
                      (Tree.witness (-6 / 5) true))
                    (Tree.witness (-50000000 / 18699419) false))
                  (Tree.witness (-1 / 2) true)))))
          (Tree.witness (-103 / 192) true)))))

private theorem cover2RRLRRLRRRLL : Exterior true false true (⟨(0), (1 / 4), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 4), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 1 cover2RRLRRLRRRLLTree (by decide +kernel)

private def cover2RRLRRLRRRLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-31 / 64) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-101 / 192) true)
              (Tree.witness (-50000000 / 18699419) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-31 / 64) true)
                    (Tree.witness (-8 / 7) true))
                  (Tree.witness (-13 / 24) true))
                (Tree.witness (-25 / 48) true))
              (Tree.witness (-48 / 19) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-95 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 91) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) false)
                    (Tree.split
                      (Tree.witness (-107 / 192) true)
                      (Tree.witness (-192 / 175) true))))
                (Tree.split
                  (Tree.witness (-1 / 8) false)
                  (Tree.witness (-9 / 16) true))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 59) true)
                  (Tree.split
                    (Tree.witness (-101 / 192) true)
                    (Tree.witness (-64 / 55) true)))
                (Tree.witness (-95 / 192) true))
              (Tree.split
                (Tree.witness (-48 / 43) true)
                (Tree.split
                  (Tree.witness (-192 / 181) true)
                  (Tree.split
                    (Tree.witness (-25 / 48) true)
                    (Tree.witness (-64 / 57) true)))))))
        (Tree.split
          (Tree.witness (-55 / 96) true)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-7 / 12) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-53 / 96) true)
                    (Tree.split
                      (Tree.witness (-7 / 12) true)
                      (Tree.witness (-192 / 163) true)))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-7 / 12) true))))))
      (Tree.split
        (Tree.split
          (Tree.witness (-25 / 48) true)
          (Tree.witness (-1 / 8) false))
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover2RRLRRLRRRLRL : Exterior true false true (⟨(1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 2 cover2RRLRRLRRRLRLTree (by decide +kernel)

private def cover2RRLRRLRRRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-91 / 192) true)
          (Tree.split
            (Tree.witness (-91 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 167) true)
                (Tree.witness (157 / 192) false))
              (Tree.witness (-47 / 96) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (-91 / 192) true)
            (Tree.witness (-192 / 155) true))
          (Tree.witness (-50000000 / 38852541) true)))
      (Tree.split
        (Tree.witness (-103 / 192) true)
        (Tree.split
          (Tree.witness (-53 / 96) true)
          (Tree.witness (27 / 32) false))))
    (Tree.witness (-1 / 2) true))

private theorem cover2RRLRRLRRRLRRL : Exterior true false true (⟨(1 / 4), (1 / 2), (3 / 4), (1), (-1 / 2), (-1 / 4), (1 / 2), (1), (0), (1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (1 / 2), (3 / 4), (1), (-1 / 2), (-1 / 4), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 3 cover2RRLRRLRRRLRRLTree (by decide +kernel)

private def cover2RRLRRLRRRLRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 169) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-101 / 192) true)
                (Tree.witness (163 / 192) false))
              (Tree.split
                (Tree.witness (-49 / 96) true)
                (Tree.witness (-32 / 27) true))))
          (Tree.witness (-23 / 48) true))
        (Tree.split
          (Tree.witness (-64 / 25) false)
          (Tree.split
            (Tree.witness (-32 / 29) true)
            (Tree.witness (-50000000 / 18699419) false))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 175) true)
            (Tree.split
              (Tree.witness (13 / 16) false)
              (Tree.witness (-96 / 83) true)))
          (Tree.split
            (Tree.witness (-8 / 7) true)
            (Tree.witness (-47 / 96) true)))
        (Tree.witness (-192 / 161) true)))
    (Tree.witness (-192 / 161) true))

private theorem cover2RRLRRLRRRLRRRLL : Exterior true false true (⟨(1 / 4), (1 / 2), (3 / 4), (1), (-1 / 4), (0), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (1 / 2), (3 / 4), (1), (-1 / 4), (0), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) 0 cover2RRLRRLRRRLRRRLLTree (by decide +kernel)

private def cover2RRLRRLRRRLRRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-107 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-109 / 192) true)
                (Tree.witness (-50000000 / 18699419) false))
              (Tree.split
                (Tree.witness (27 / 32) false)
                (Tree.witness (-50000000 / 18699419) false))))
          (Tree.witness (-115 / 192) true))
        (Tree.witness (-53 / 96) true)))
    (Tree.split
      (Tree.witness (77 / 96) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (155 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (157 / 192) false)
                (Tree.witness (-50000000 / 18699419) false))
              (Tree.witness (41 / 48) false)))
          (Tree.witness (51 / 64) false))
        (Tree.split
          (Tree.split
            (Tree.witness (5 / 6) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-53 / 96) true)
                (Tree.witness (-50000000 / 18699419) false))
              (Tree.split
                (Tree.witness (-101 / 192) true)
                (Tree.witness (-50000000 / 18699419) false))))
          (Tree.witness (-55 / 96) true)))))

private theorem cover2RRLRRLRRRLRRRLRL : Exterior true false true (⟨(1 / 4), (3 / 8), (3 / 4), (1), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (3 / 8), (3 / 4), (1), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 1 cover2RRLRRLRRRLRRRLRLTree (by decide +kernel)

private def cover2RRLRRLRRRLRRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-13 / 24) true)
            (Tree.split
              (Tree.witness (-107 / 192) true)
              (Tree.witness (-192 / 161) true)))
          (Tree.witness (-29 / 48) true))
        (Tree.witness (-109 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-53 / 96) true)
                (Tree.witness (-50000000 / 18699419) false))
              (Tree.witness (-64 / 55) true))
            (Tree.witness (-96 / 85) true))
          (Tree.split
            (Tree.witness (-7 / 12) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-19 / 32) true)
                (Tree.split
                  (Tree.witness (167 / 192) false)
                  (Tree.witness (-113 / 192) true))))))
        (Tree.split
          (Tree.split
            (Tree.witness (-17 / 32) true)
            (Tree.witness (-32 / 27) true))
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (5 / 6) false)
            (Tree.witness (-50000000 / 38852541) true))
          (Tree.witness (155 / 192) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-13 / 24) true)
            (Tree.witness (-50000000 / 38852541) true))
          (Tree.witness (-7 / 12) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 169) true)
          (Tree.witness (55 / 64) false))
        (Tree.split
          (Tree.witness (-50000000 / 38852541) true)
          (Tree.split
            (Tree.witness (161 / 192) false)
            (Tree.split
              (Tree.witness (-55 / 96) true)
              (Tree.witness (-50000000 / 38852541) true)))))))

private theorem cover2RRLRRLRRRLRRRLRR : Exterior true false true (⟨(3 / 8), (1 / 2), (3 / 4), (1), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(3 / 8), (1 / 2), (3 / 4), (1), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 1 cover2RRLRRLRRRLRRRLRRTree (by decide +kernel)


private theorem cover2RRLRRLRRRLRRRLR : Exterior true false true (⟨(1 / 4), (1 / 2), (3 / 4), (1), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (3 / 4), (1), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 0 = (⟨(1 / 4), (3 / 8), (3 / 4), (1), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (3 / 4), (1), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 0 = (⟨(3 / 8), (1 / 2), (3 / 4), (1), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 4), (1 / 2), (3 / 4), (1), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover2RRLRRLRRRLRRRLRL) (hr.symm ▸ cover2RRLRRLRRRLRRRLRR)


private theorem cover2RRLRRLRRRLRRRL : Exterior true false true (⟨(1 / 4), (1 / 2), (3 / 4), (1), (-1 / 4), (0), (1 / 2), (3 / 4), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (3 / 4), (1), (-1 / 4), (0), (1 / 2), (3 / 4), (0), (1 / 2)⟩ : Box) 4 = (⟨(1 / 4), (1 / 2), (3 / 4), (1), (-1 / 4), (0), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (3 / 4), (1), (-1 / 4), (0), (1 / 2), (3 / 4), (0), (1 / 2)⟩ : Box) 4 = (⟨(1 / 4), (1 / 2), (3 / 4), (1), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 4), (1 / 2), (3 / 4), (1), (-1 / 4), (0), (1 / 2), (3 / 4), (0), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover2RRLRRLRRRLRRRLL) (hr.symm ▸ cover2RRLRRLRRRLRRRLR)

private def cover2RRLRRLRRRLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-25 / 48) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 55) true)
              (Tree.witness (-103 / 192) true))
            (Tree.witness (-33 / 64) true)))
        (Tree.split
          (Tree.witness (-95 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) true)
              (Tree.split
                (Tree.witness (-1 / 2) true)
                (Tree.witness (-50000000 / 38852541) true)))
            (Tree.split
              (Tree.witness (-64 / 55) true)
              (Tree.witness (-103 / 192) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-1 / 2) true)
          (Tree.witness (-192 / 157) true))
        (Tree.witness (-50000000 / 38852541) true)))
    (Tree.split
      (Tree.witness (-53 / 96) true)
      (Tree.split
        (Tree.witness (-109 / 192) true)
        (Tree.split
          (Tree.witness (-9 / 16) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) true)
              (Tree.witness (-113 / 192) true))
            (Tree.witness (-109 / 192) true))))))

private theorem cover2RRLRRLRRRLRRRR : Exterior true false true (⟨(1 / 4), (1 / 2), (3 / 4), (1), (-1 / 4), (0), (3 / 4), (1), (0), (1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (1 / 2), (3 / 4), (1), (-1 / 4), (0), (3 / 4), (1), (0), (1 / 2)⟩ : Box) 4 cover2RRLRRLRRRLRRRRTree (by decide +kernel)


private theorem cover2RRLRRLRRRLRRR : Exterior true false true (⟨(1 / 4), (1 / 2), (3 / 4), (1), (-1 / 4), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (3 / 4), (1), (-1 / 4), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 3 = (⟨(1 / 4), (1 / 2), (3 / 4), (1), (-1 / 4), (0), (1 / 2), (3 / 4), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (3 / 4), (1), (-1 / 4), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 3 = (⟨(1 / 4), (1 / 2), (3 / 4), (1), (-1 / 4), (0), (3 / 4), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 4), (1 / 2), (3 / 4), (1), (-1 / 4), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover2RRLRRLRRRLRRRL) (hr.symm ▸ cover2RRLRRLRRRLRRRR)


private theorem cover2RRLRRLRRRLRR : Exterior true false true (⟨(1 / 4), (1 / 2), (3 / 4), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (3 / 4), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 2 = (⟨(1 / 4), (1 / 2), (3 / 4), (1), (-1 / 2), (-1 / 4), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (3 / 4), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 2 = (⟨(1 / 4), (1 / 2), (3 / 4), (1), (-1 / 4), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 4), (1 / 2), (3 / 4), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover2RRLRRLRRRLRRL) (hr.symm ▸ cover2RRLRRLRRRLRRR)


private theorem cover2RRLRRLRRRLR : Exterior true false true (⟨(1 / 4), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 1 = (⟨(1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 1 = (⟨(1 / 4), (1 / 2), (3 / 4), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 4), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover2RRLRRLRRRLRL) (hr.symm ▸ cover2RRLRRLRRRLRR)


private theorem cover2RRLRRLRRRL : Exterior true false true (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 0 = (⟨(0), (1 / 4), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover2RRLRRLRRRLL) (hr.symm ▸ cover2RRLRRLRRRLR)

private def cover2RRLRRLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.witness (145 / 192) false))
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.witness (-7 / 12) true)
        (Tree.split
          (Tree.witness (5 / 6) false)
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover2RRLRRLRRRR : Exterior true false true (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 0 cover2RRLRRLRRRRTree (by decide +kernel)


private theorem cover2RRLRRLRRR : Exterior true false true (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover2RRLRRLRRRL) (hr.symm ▸ cover2RRLRRLRRRR)


private theorem cover2RRLRRLRR : Exterior true false true (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover2RRLRRLRRL) (hr.symm ▸ cover2RRLRRLRRR)


private theorem cover2RRLRRLR : Exterior true false true (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover2RRLRRLRL) (hr.symm ▸ cover2RRLRRLRR)

public theorem cover2RRLRRLR_checked : Exterior true false true (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := cover2RRLRRLR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRRTree : Tree :=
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
                (Tree.witness (-48 / 37) false)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-50000000 / 38852541) false))))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-48 / 37) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (-192 / 71) true))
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
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRRTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRR_checked : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRR
private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLRLLLLTree : Tree :=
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
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (25000000 / 5300587) true)))))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (15679283 / 100000000) false))))))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLRLLLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (33 / 64), (133 / 256), (77 / 128), (39 / 64), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (33 / 64), (133 / 256), (77 / 128), (39 / 64), (17 / 64), (35 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-48 / 37) false)
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-48 / 37) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-48 / 37) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-48 / 37) false))
                    (Tree.witness (192 / 41) true)))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-48 / 37) false)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-48 / 37) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-48 / 37) false)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (5 / 32) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-48 / 37) false)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-48 / 37) false)))
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (192 / 41) true)
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (-1638027 / 6250000) true)))
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-48 / 37) false)
                          (Tree.witness (-1638027 / 6250000) true))
                        (Tree.split
                          (Tree.witness (5 / 32) false)
                          (Tree.witness (-1638027 / 6250000) true)))))))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-48 / 37) false)))
                  (Tree.witness (5 / 32) false))))))))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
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
            (Tree.witness (-48 / 37) false)))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLRLLLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (77 / 128), (39 / 64), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (77 / 128), (39 / 64), (17 / 64), (35 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLRLLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (33 / 64), (67 / 128), (77 / 128), (39 / 64), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (33 / 64), (67 / 128), (77 / 128), (39 / 64), (17 / 64), (35 / 128)⟩ : Box) 2 = (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (33 / 64), (133 / 256), (77 / 128), (39 / 64), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (33 / 64), (67 / 128), (77 / 128), (39 / 64), (17 / 64), (35 / 128)⟩ : Box) 2 = (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (77 / 128), (39 / 64), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (33 / 64), (67 / 128), (77 / 128), (39 / 64), (17 / 64), (35 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLRLLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.split
          (Tree.witness (5 / 32) false)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLRLLRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-95 / 256), (-47 / 128), (33 / 64), (133 / 256), (77 / 128), (39 / 64), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-95 / 256), (-47 / 128), (33 / 64), (133 / 256), (77 / 128), (39 / 64), (17 / 64), (35 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-48 / 37) false)
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-59 / 96) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (-48 / 37) false)))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (192 / 41) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-48 / 37) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-48 / 37) false))
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-48 / 37) false))))
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.split
                        (Tree.witness (192 / 41) true)
                        (Tree.split
                          (Tree.witness (-48 / 37) false)
                          (Tree.witness (192 / 41) true))))
                    (Tree.witness (25000000 / 5300587) true))))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 41) true)
                      (Tree.witness (-48 / 37) false))
                    (Tree.witness (192 / 41) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.split
                            (Tree.witness (-48 / 37) false)
                            (Tree.witness (15679283 / 100000000) false)))
                        (Tree.witness (15679283 / 100000000) false)))
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.split
                        (Tree.witness (192 / 41) true)
                        (Tree.witness (15679283 / 100000000) false))))))))
          (Tree.witness (192 / 41) true))))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (192 / 41) true))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-48 / 37) false))
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.witness (-48 / 37) false)))
        (Tree.split
          (Tree.witness (5 / 32) false)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (192 / 41) true))
              (Tree.witness (15679283 / 100000000) false)))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLRLLRR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-95 / 256), (-47 / 128), (133 / 256), (67 / 128), (77 / 128), (39 / 64), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-95 / 256), (-47 / 128), (133 / 256), (67 / 128), (77 / 128), (39 / 64), (17 / 64), (35 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLRLLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-95 / 256), (-47 / 128), (33 / 64), (67 / 128), (77 / 128), (39 / 64), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-95 / 256), (-47 / 128), (33 / 64), (67 / 128), (77 / 128), (39 / 64), (17 / 64), (35 / 128)⟩ : Box) 2 = (⟨(-23 / 128), (-45 / 256), (-95 / 256), (-47 / 128), (33 / 64), (133 / 256), (77 / 128), (39 / 64), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-95 / 256), (-47 / 128), (33 / 64), (67 / 128), (77 / 128), (39 / 64), (17 / 64), (35 / 128)⟩ : Box) 2 = (⟨(-23 / 128), (-45 / 256), (-95 / 256), (-47 / 128), (133 / 256), (67 / 128), (77 / 128), (39 / 64), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-95 / 256), (-47 / 128), (33 / 64), (67 / 128), (77 / 128), (39 / 64), (17 / 64), (35 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLRLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (77 / 128), (39 / 64), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (77 / 128), (39 / 64), (17 / 64), (35 / 128)⟩ : Box) 1 = (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (33 / 64), (67 / 128), (77 / 128), (39 / 64), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (77 / 128), (39 / 64), (17 / 64), (35 / 128)⟩ : Box) 1 = (⟨(-23 / 128), (-45 / 256), (-95 / 256), (-47 / 128), (33 / 64), (67 / 128), (77 / 128), (39 / 64), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (77 / 128), (39 / 64), (17 / 64), (35 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLRLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLRLRTree : Tree :=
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
                              (Tree.witness (-1638027 / 6250000) true))
                            (Tree.witness (15679283 / 100000000) false))))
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
                          (Tree.witness (192 / 41) true)
                          (Tree.split
                            (Tree.split
                              (Tree.witness (15679283 / 100000000) false)
                              (Tree.witness (192 / 41) true))
                            (Tree.witness (15679283 / 100000000) false)))
                        (Tree.witness (192 / 41) true))
                      (Tree.witness (15679283 / 100000000) false)))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.witness (15679283 / 100000000) false))))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLRLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (77 / 128), (39 / 64), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (77 / 128), (39 / 64), (17 / 64), (35 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (77 / 128), (39 / 64), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (77 / 128), (39 / 64), (17 / 64), (35 / 128)⟩ : Box) 0 = (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (77 / 128), (39 / 64), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (77 / 128), (39 / 64), (17 / 64), (35 / 128)⟩ : Box) 0 = (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (77 / 128), (39 / 64), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (77 / 128), (39 / 64), (17 / 64), (35 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLRRLTree : Tree :=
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
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 41) true)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (25000000 / 5300587) true)))
                    (Tree.witness (25000000 / 5300587) true))))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true))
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
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.split
                            (Tree.witness (192 / 41) true)
                            (Tree.witness (15679283 / 100000000) false)))))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 41) true)
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (25000000 / 5300587) true))))))
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLRRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLRRRTree : Tree :=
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
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 41) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (25000000 / 5300587) true)
                          (Tree.split
                            (Tree.witness (192 / 41) true)
                            (Tree.witness (-1638027 / 6250000) true)))
                        (Tree.witness (25000000 / 5300587) true)))
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (192 / 41) true))
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (29 / 192) false)
                        (Tree.witness (192 / 41) true))
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.witness (192 / 41) true)))
          (Tree.witness (-1638027 / 6250000) true))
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
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.witness (29 / 192) false))))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLRRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 0 = (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 0 = (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (77 / 128), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (77 / 128), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (77 / 128), (39 / 64), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (77 / 128), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (77 / 128), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLRR)

public theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLR_checked : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (77 / 128), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLR
private def cover5LLRRRRRRRLRRLRRLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 143) false)
          (Tree.split
            (Tree.witness (-48 / 35) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 61) false)
                  (Tree.witness (-32 / 23) false))
                (Tree.witness (-96 / 71) false))
              (Tree.witness (192 / 125) false))))
        (Tree.split
          (Tree.witness (-96 / 71) false)
          (Tree.split
            (Tree.witness (-48 / 35) false)
            (Tree.split
              (Tree.witness (-192 / 139) false)
              (Tree.split
                (Tree.witness (48 / 31) false)
                (Tree.witness (-64 / 47) false))))))
      (Tree.witness (-192 / 143) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 71) false)
            (Tree.split
              (Tree.witness (-64 / 47) false)
              (Tree.witness (192 / 43) true)))
          (Tree.witness (48 / 11) true))
        (Tree.split
          (Tree.witness (-192 / 139) false)
          (Tree.witness (192 / 47) true)))
      (Tree.witness (-64 / 47) false)))

private theorem cover5LLRRRRRRRLRRLRRLLRRRL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) 1 cover5LLRRRRRRRLRRLRRLLRRRLTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRRLRRLLRRRL_checked : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) := cover5LLRRRRRRRLRRLRRLLRRRL
private def cover5LLRRRRRRRRRRLRLRLRRLLLRLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-5 / 16) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-5 / 16) true)
                  (Tree.split
                    (Tree.witness (-29 / 96) true)
                    (Tree.witness (-65 / 96) true)))
                (Tree.split
                  (Tree.witness (-5 / 16) true)
                  (Tree.witness (-131 / 192) true)))
              (Tree.witness (-61 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-5 / 16) true)
                  (Tree.split
                    (Tree.witness (-29 / 96) true)
                    (Tree.witness (-32 / 23) false)))
                (Tree.split
                  (Tree.witness (-5 / 16) true)
                  (Tree.witness (-43 / 64) true)))
              (Tree.witness (-61 / 192) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-43 / 64) true)
              (Tree.witness (-5 / 16) true))
            (Tree.split
              (Tree.witness (-32 / 23) false)
              (Tree.witness (-5 / 16) true)))))
      (Tree.split
        (Tree.witness (-59 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-131 / 192) true)
              (Tree.witness (-61 / 192) true))
            (Tree.split
              (Tree.witness (-65 / 96) true)
              (Tree.witness (-61 / 192) true)))
          (Tree.split
            (Tree.witness (-65 / 96) true)
            (Tree.split
              (Tree.witness (-67 / 96) true)
              (Tree.witness (-59 / 192) true))))))
    (Tree.witness (-21 / 64) true))

private theorem cover5LLRRRRRRRRRRLRLRLRRLLLRLLLLLL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (11 / 16), (23 / 32), (7 / 8), (29 / 32), (1 / 2), (9 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (11 / 16), (23 / 32), (7 / 8), (29 / 32), (1 / 2), (9 / 16)⟩ : Box) 4 cover5LLRRRRRRRRRRLRLRLRRLLLRLLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRRRRLRLRLRRLLLRLLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-5 / 16) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-29 / 96) true)
                (Tree.split
                  (Tree.witness (-5 / 16) true)
                  (Tree.split
                    (Tree.witness (-29 / 96) true)
                    (Tree.witness (-11 / 16) true))))
              (Tree.witness (-61 / 192) true))
            (Tree.witness (-19 / 64) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 139) false)
              (Tree.witness (-5 / 16) true))
            (Tree.witness (-24 / 17) false))))
      (Tree.split
        (Tree.witness (-59 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-59 / 192) true)
                  (Tree.witness (-133 / 192) true))
                (Tree.witness (-133 / 192) true))
              (Tree.witness (-61 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-59 / 192) true)
                  (Tree.witness (-11 / 16) true))
                (Tree.witness (-133 / 192) true))
              (Tree.witness (-61 / 192) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-67 / 96) true)
              (Tree.witness (-59 / 192) true))
            (Tree.split
              (Tree.witness (-67 / 96) true)
              (Tree.witness (-59 / 192) true))))))
    (Tree.witness (-21 / 64) true))

private theorem cover5LLRRRRRRRRRRLRLRLRRLLLRLLLLLR : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (11 / 16), (23 / 32), (29 / 32), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (11 / 16), (23 / 32), (29 / 32), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) 4 cover5LLRRRRRRRRRRLRLRLRRLLLRLLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRRRRLRLRLRRLLLRLLLLL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (11 / 16), (23 / 32), (7 / 8), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (11 / 16), (23 / 32), (7 / 8), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) 3 = (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (11 / 16), (23 / 32), (7 / 8), (29 / 32), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (11 / 16), (23 / 32), (7 / 8), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) 3 = (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (11 / 16), (23 / 32), (29 / 32), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (11 / 16), (23 / 32), (7 / 8), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRRRRLRLRLRRLLLRLLLLLL) (hr.symm ▸ cover5LLRRRRRRRRRRLRLRLRRLLLRLLLLLR)

private def cover5LLRRRRRRRRRRLRLRLRRLLLRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 139) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-2 / 3) true)
              (Tree.split
                (Tree.witness (-133 / 192) true)
                (Tree.witness (-31 / 96) true)))
            (Tree.witness (-11 / 16) true))
          (Tree.witness (-133 / 192) true)))
      (Tree.witness (-61 / 192) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 139) false)
        (Tree.split
          (Tree.witness (-192 / 137) false)
          (Tree.witness (-11 / 16) true)))
      (Tree.witness (-61 / 192) true)))

private theorem cover5LLRRRRRRRRRRLRLRLRRLLLRLLLLR : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (23 / 32), (3 / 4), (7 / 8), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (23 / 32), (3 / 4), (7 / 8), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) 3 cover5LLRRRRRRRRRRLRLRLRRLLLRLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRRRRLRLRLRRLLLRLLLL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (11 / 16), (3 / 4), (7 / 8), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (11 / 16), (3 / 4), (7 / 8), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) 2 = (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (11 / 16), (23 / 32), (7 / 8), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (11 / 16), (3 / 4), (7 / 8), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) 2 = (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (23 / 32), (3 / 4), (7 / 8), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (11 / 16), (3 / 4), (7 / 8), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRRRRLRLRLRRLLLRLLLLL) (hr.symm ▸ cover5LLRRRRRRRRRRLRLRLRRLLLRLLLLR)

private def cover5LLRRRRRRRRRRLRLRLRRLLLRLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-65 / 96) true)
              (Tree.witness (192 / 47) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (4) true)
                    (Tree.witness (-11 / 16) true))
                  (Tree.witness (-133 / 192) true))
                (Tree.witness (-133 / 192) true))
              (Tree.witness (4) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-67 / 96) true)
              (Tree.split
                (Tree.witness (4) true)
                (Tree.witness (-11 / 16) true)))
            (Tree.split
              (Tree.witness (-67 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 137) false)
                  (Tree.witness (-131 / 192) true))
                (Tree.witness (-11 / 16) true)))))
        (Tree.witness (4) true))
      (Tree.witness (-65 / 96) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-5 / 16) true)
        (Tree.witness (96 / 23) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-61 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-43 / 64) true)
              (Tree.witness (-1 / 3) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-59 / 192) true)
                (Tree.witness (-11 / 16) true))
              (Tree.witness (-21 / 64) true))))
        (Tree.witness (192 / 47) true))))

private theorem cover5LLRRRRRRRRRRLRLRLRRLLLRLLLRLL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (11 / 16), (23 / 32), (7 / 8), (29 / 32), (1 / 2), (9 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (11 / 16), (23 / 32), (7 / 8), (29 / 32), (1 / 2), (9 / 16)⟩ : Box) 4 cover5LLRRRRRRRRRRLRLRLRRLLLRLLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRRRRLRLRLRRLLLRLLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-11 / 16) true)
                      (Tree.witness (-29 / 96) true))
                    (Tree.split
                      (Tree.witness (-11 / 16) true)
                      (Tree.witness (-29 / 96) true)))
                  (Tree.witness (-131 / 192) true))
                (Tree.witness (-11 / 16) true))
              (Tree.witness (-133 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-5 / 16) true)
                (Tree.witness (192 / 47) true))
              (Tree.split
                (Tree.witness (-59 / 192) true)
                (Tree.witness (4) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-11 / 16) true)
                      (Tree.witness (-59 / 192) true))
                    (Tree.witness (-7 / 24) true))
                  (Tree.witness (-32 / 23) false))
                (Tree.witness (-131 / 192) true))
              (Tree.witness (-11 / 16) true))
            (Tree.split
              (Tree.witness (-19 / 64) true)
              (Tree.split
                (Tree.witness (-59 / 192) true)
                (Tree.split
                  (Tree.witness (-29 / 96) true)
                  (Tree.split
                    (Tree.witness (-131 / 192) true)
                    (Tree.split
                      (Tree.witness (-67 / 96) true)
                      (Tree.witness (-59 / 192) true))))))))
        (Tree.split
          (Tree.split
            (Tree.witness (-133 / 192) true)
            (Tree.split
              (Tree.witness (-192 / 137) false)
              (Tree.witness (-131 / 192) true)))
          (Tree.split
            (Tree.witness (-133 / 192) true)
            (Tree.split
              (Tree.witness (-192 / 137) false)
              (Tree.split
                (Tree.witness (-19 / 64) true)
                (Tree.witness (-133 / 192) true))))))
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 47) true)
          (Tree.split
            (Tree.witness (-67 / 96) true)
            (Tree.witness (192 / 47) true)))
        (Tree.witness (-133 / 192) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-45 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-59 / 192) true)
                (Tree.witness (-133 / 192) true))
              (Tree.witness (-133 / 192) true)))
          (Tree.split
            (Tree.witness (-45 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-59 / 192) true)
                (Tree.witness (-11 / 16) true))
              (Tree.witness (-133 / 192) true))))
        (Tree.witness (-67 / 96) true))
      (Tree.witness (-45 / 64) true)))

private theorem cover5LLRRRRRRRRRRLRLRLRRLLLRLLLRLRL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (11 / 16), (23 / 32), (29 / 32), (15 / 16), (1 / 2), (17 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (11 / 16), (23 / 32), (29 / 32), (15 / 16), (1 / 2), (17 / 32)⟩ : Box) 0 cover5LLRRRRRRRRRRLRLRLRRLLLRLLLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRRRRLRLRLRRLLLRLLLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-5 / 16) true)
      (Tree.witness (4) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-5 / 16) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-59 / 192) true)
              (Tree.witness (-11 / 16) true))
            (Tree.witness (-21 / 64) true))
          (Tree.witness (-29 / 96) true)))
      (Tree.split
        (Tree.witness (4) true)
        (Tree.split
          (Tree.witness (4) true)
          (Tree.split
            (Tree.witness (-67 / 96) true)
            (Tree.witness (4) true))))))

private theorem cover5LLRRRRRRRRRRLRLRLRRLLLRLLLRLRR : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (11 / 16), (23 / 32), (29 / 32), (15 / 16), (17 / 32), (9 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (11 / 16), (23 / 32), (29 / 32), (15 / 16), (17 / 32), (9 / 16)⟩ : Box) 0 cover5LLRRRRRRRRRRLRLRLRRLLLRLLLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRRRRLRLRLRRLLLRLLLRLR : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (11 / 16), (23 / 32), (29 / 32), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (11 / 16), (23 / 32), (29 / 32), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) 4 = (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (11 / 16), (23 / 32), (29 / 32), (15 / 16), (1 / 2), (17 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (11 / 16), (23 / 32), (29 / 32), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) 4 = (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (11 / 16), (23 / 32), (29 / 32), (15 / 16), (17 / 32), (9 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (11 / 16), (23 / 32), (29 / 32), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRRRRLRLRLRRLLLRLLLRLRL) (hr.symm ▸ cover5LLRRRRRRRRRRLRLRLRRLLLRLLLRLRR)


private theorem cover5LLRRRRRRRRRRLRLRLRRLLLRLLLRL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (11 / 16), (23 / 32), (7 / 8), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (11 / 16), (23 / 32), (7 / 8), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) 3 = (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (11 / 16), (23 / 32), (7 / 8), (29 / 32), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (11 / 16), (23 / 32), (7 / 8), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) 3 = (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (11 / 16), (23 / 32), (29 / 32), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (11 / 16), (23 / 32), (7 / 8), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRRRRLRLRLRRLLLRLLLRLL) (hr.symm ▸ cover5LLRRRRRRRRRRLRLRLRRLLLRLLLRLR)

private def cover5LLRRRRRRRRRRLRLRLRRLLLRLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-133 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 137) false)
                  (Tree.witness (-131 / 192) true))
                (Tree.witness (-21 / 64) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-32 / 23) false)
                  (Tree.witness (-65 / 96) true))
                (Tree.witness (-21 / 64) true)))
            (Tree.witness (-24 / 17) false))
          (Tree.split
            (Tree.witness (4) true)
            (Tree.witness (-131 / 192) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-133 / 192) true)
                (Tree.witness (-21 / 64) true))
              (Tree.split
                (Tree.witness (-133 / 192) true)
                (Tree.witness (-31 / 96) true)))
            (Tree.witness (-11 / 16) true))
          (Tree.witness (-133 / 192) true))))
    (Tree.split
      (Tree.witness (-11 / 16) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-24 / 17) false)
                (Tree.witness (-21 / 64) true))
              (Tree.split
                (Tree.witness (-192 / 137) false)
                (Tree.witness (-31 / 96) true)))
            (Tree.witness (-32 / 23) false))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 49) true)
              (Tree.split
                (Tree.witness (-131 / 192) true)
                (Tree.witness (192 / 49) true)))
            (Tree.witness (-192 / 137) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-133 / 192) true)
                (Tree.witness (-31 / 96) true))
              (Tree.split
                (Tree.witness (-11 / 16) true)
                (Tree.witness (-31 / 96) true)))
            (Tree.witness (-131 / 192) true))
          (Tree.witness (-11 / 16) true)))))

private theorem cover5LLRRRRRRRRRRLRLRLRRLLLRLLLRR : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (23 / 32), (3 / 4), (7 / 8), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (23 / 32), (3 / 4), (7 / 8), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) 3 cover5LLRRRRRRRRRRLRLRLRRLLLRLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRRRRLRLRLRRLLLRLLLR : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (11 / 16), (3 / 4), (7 / 8), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (11 / 16), (3 / 4), (7 / 8), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) 2 = (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (11 / 16), (23 / 32), (7 / 8), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (11 / 16), (3 / 4), (7 / 8), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) 2 = (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (23 / 32), (3 / 4), (7 / 8), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (11 / 16), (3 / 4), (7 / 8), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRRRRLRLRLRRLLLRLLLRL) (hr.symm ▸ cover5LLRRRRRRRRRRLRLRLRRLLLRLLLRR)


private theorem cover5LLRRRRRRRRRRLRLRLRRLLLRLLL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (7 / 8), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (7 / 8), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) 1 = (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (11 / 16), (3 / 4), (7 / 8), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (7 / 8), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) 1 = (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (11 / 16), (3 / 4), (7 / 8), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (7 / 8), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRRRRLRLRLRRLLLRLLLL) (hr.symm ▸ cover5LLRRRRRRRRRRLRLRLRRLLLRLLLR)

private def cover5LLRRRRRRRRRRLRLRLRRLLLRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-5 / 16) true)
              (Tree.witness (-43 / 64) true))
            (Tree.witness (-131 / 192) true))
          (Tree.witness (-11 / 16) true))
        (Tree.witness (-31 / 96) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-5 / 16) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-67 / 96) true)
                  (Tree.witness (-31 / 96) true))
                (Tree.witness (-29 / 96) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-45 / 64) true)
                  (Tree.witness (-5 / 16) true))
                (Tree.split
                  (Tree.witness (-45 / 64) true)
                  (Tree.witness (-5 / 16) true)))
              (Tree.witness (-67 / 96) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-29 / 96) true)
              (Tree.witness (-67 / 96) true))
            (Tree.witness (-45 / 64) true)))
        (Tree.witness (-61 / 192) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-67 / 96) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-1 / 3) true)
            (Tree.split
              (Tree.witness (-61 / 192) true)
              (Tree.witness (-133 / 192) true)))
          (Tree.split
            (Tree.witness (-21 / 64) true)
            (Tree.witness (-67 / 96) true))))
      (Tree.split
        (Tree.witness (-133 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-21 / 64) true)
            (Tree.split
              (Tree.witness (-61 / 192) true)
              (Tree.witness (-11 / 16) true)))
          (Tree.split
            (Tree.witness (-21 / 64) true)
            (Tree.witness (-67 / 96) true))))))

private theorem cover5LLRRRRRRRRRRLRLRLRRLLLRLLRL : Exterior false true false (⟨(-3 / 32), (-1 / 16), (-1 / 4), (-7 / 32), (11 / 16), (3 / 4), (7 / 8), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 32), (-1 / 16), (-1 / 4), (-7 / 32), (11 / 16), (3 / 4), (7 / 8), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) 2 cover5LLRRRRRRRRRRLRLRLRRLLLRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRRRRLRLRLRRLLLRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-45 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-11 / 16) true)
                  (Tree.witness (-1 / 3) true))
                (Tree.split
                  (Tree.witness (-131 / 192) true)
                  (Tree.witness (-1 / 3) true)))
              (Tree.split
                (Tree.witness (-65 / 96) true)
                (Tree.split
                  (Tree.witness (-45 / 64) true)
                  (Tree.witness (-21 / 64) true))))
            (Tree.witness (-65 / 96) true))
          (Tree.witness (-11 / 16) true)))
      (Tree.split
        (Tree.witness (-45 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-59 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-67 / 96) true)
                  (Tree.witness (-31 / 96) true))
                (Tree.split
                  (Tree.witness (-67 / 96) true)
                  (Tree.witness (-31 / 96) true))))
            (Tree.split
              (Tree.split
                (Tree.witness (4) true)
                (Tree.split
                  (Tree.witness (-45 / 64) true)
                  (Tree.witness (4) true)))
              (Tree.witness (-67 / 96) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-65 / 96) true)
                (Tree.split
                  (Tree.witness (-17 / 24) true)
                  (Tree.witness (-31 / 96) true)))
              (Tree.witness (-45 / 64) true))
            (Tree.witness (-17 / 24) true)))))
    (Tree.witness (-133 / 192) true))

private theorem cover5LLRRRRRRRRRRLRLRLRRLLLRLLRR : Exterior false true false (⟨(-3 / 32), (-1 / 16), (-7 / 32), (-3 / 16), (11 / 16), (3 / 4), (7 / 8), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 32), (-1 / 16), (-7 / 32), (-3 / 16), (11 / 16), (3 / 4), (7 / 8), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) 2 cover5LLRRRRRRRRRRLRLRLRRLLLRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRRRRLRLRLRRLLLRLLR : Exterior false true false (⟨(-3 / 32), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (7 / 8), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 32), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (7 / 8), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) 1 = (⟨(-3 / 32), (-1 / 16), (-1 / 4), (-7 / 32), (11 / 16), (3 / 4), (7 / 8), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 32), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (7 / 8), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) 1 = (⟨(-3 / 32), (-1 / 16), (-7 / 32), (-3 / 16), (11 / 16), (3 / 4), (7 / 8), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 32), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (7 / 8), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRRRRLRLRLRRLLLRLLRL) (hr.symm ▸ cover5LLRRRRRRRRRRLRLRLRRLLLRLLRR)


private theorem cover5LLRRRRRRRRRRLRLRLRRLLLRLL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (7 / 8), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (7 / 8), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) 0 = (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (7 / 8), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (7 / 8), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) 0 = (⟨(-3 / 32), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (7 / 8), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (7 / 8), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRRRRLRLRLRRLLLRLLL) (hr.symm ▸ cover5LLRRRRRRRRRRLRLRLRRLLLRLLR)

private def cover5LLRRRRRRRRRRLRLRLRRLLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-67 / 192) true)
      (Tree.split
        (Tree.witness (-21 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-61 / 192) true)
              (Tree.split
                (Tree.witness (-65 / 192) true)
                (Tree.witness (192 / 49) true)))
            (Tree.witness (-17 / 48) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-61 / 192) true)
              (Tree.split
                (Tree.witness (-1 / 3) true)
                (Tree.split
                  (Tree.witness (-31 / 96) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-11 / 16) true)
                      (Tree.witness (-65 / 192) true))
                    (Tree.split
                      (Tree.witness (-65 / 96) true)
                      (Tree.witness (-1 / 3) true))))))
            (Tree.witness (-67 / 192) true)))))
    (Tree.split
      (Tree.witness (-11 / 32) true)
      (Tree.split
        (Tree.witness (-61 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-65 / 192) true)
                (Tree.split
                  (Tree.witness (-61 / 192) true)
                  (Tree.witness (-133 / 192) true)))
              (Tree.split
                (Tree.witness (-1 / 3) true)
                (Tree.witness (-67 / 96) true)))
            (Tree.witness (-17 / 48) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1 / 3) true)
                (Tree.split
                  (Tree.witness (-5 / 16) true)
                  (Tree.witness (-11 / 16) true)))
              (Tree.split
                (Tree.witness (-21 / 64) true)
                (Tree.witness (-67 / 96) true)))
            (Tree.witness (-67 / 192) true))))))

private theorem cover5LLRRRRRRRRRRLRLRLRRLLLRLR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (7 / 8), (15 / 16), (9 / 16), (5 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (7 / 8), (15 / 16), (9 / 16), (5 / 8)⟩ : Box) 0 cover5LLRRRRRRRRRRLRLRLRRLLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRRRRLRLRLRRLLLRL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (7 / 8), (15 / 16), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (7 / 8), (15 / 16), (1 / 2), (5 / 8)⟩ : Box) 4 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (7 / 8), (15 / 16), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (7 / 8), (15 / 16), (1 / 2), (5 / 8)⟩ : Box) 4 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (7 / 8), (15 / 16), (9 / 16), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (7 / 8), (15 / 16), (1 / 2), (5 / 8)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRRRRLRLRLRRLLLRLL) (hr.symm ▸ cover5LLRRRRRRRRRRLRLRLRRLLLRLR)

private def cover5LLRRRRRRRRRRLRLRLRRLLLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-5 / 16) true)
            (Tree.split
              (Tree.witness (-29 / 96) true)
              (Tree.witness (-192 / 137) false)))
          (Tree.split
            (Tree.witness (-59 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-19 / 64) true)
                    (Tree.witness (-11 / 16) true))
                  (Tree.witness (-61 / 192) true))
                (Tree.witness (-19 / 64) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-133 / 192) true)
                  (Tree.witness (-59 / 192) true))
                (Tree.split
                  (Tree.witness (-11 / 16) true)
                  (Tree.witness (-5 / 16) true))))))
        (Tree.witness (-31 / 96) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-19 / 64) true)
          (Tree.split
            (Tree.witness (-5 / 16) true)
            (Tree.split
              (Tree.witness (-29 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (23 / 192) false)
                  (Tree.witness (-5 / 16) true))
                (Tree.witness (-7 / 24) true)))))
        (Tree.witness (-31 / 96) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 137) false)
        (Tree.witness (-61 / 192) true))
      (Tree.split
        (Tree.witness (-32 / 23) false)
        (Tree.witness (-61 / 192) true))))

private theorem cover5LLRRRRRRRRRRLRLRLRRLLLRRLLL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (11 / 16), (3 / 4), (15 / 16), (1), (1 / 2), (9 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (11 / 16), (3 / 4), (15 / 16), (1), (1 / 2), (9 / 16)⟩ : Box) 2 cover5LLRRRRRRRRRRLRLRLRRLLLRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRRRRLRLRLRRLLLRRLLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-24 / 17) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-131 / 192) true)
                    (Tree.witness (-7 / 24) true))
                  (Tree.witness (-67 / 96) true))
                (Tree.witness (-67 / 96) true)))
            (Tree.witness (-19 / 64) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 137) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-19 / 64) true)
                  (Tree.witness (-133 / 192) true))
                (Tree.witness (-67 / 96) true)))
            (Tree.witness (-29 / 96) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-11 / 16) true)
            (Tree.split
              (Tree.witness (-32 / 23) false)
              (Tree.split
                (Tree.witness (-29 / 96) true)
                (Tree.witness (-133 / 192) true))))
          (Tree.witness (-24 / 17) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-67 / 96) true)
            (Tree.witness (4) true))
          (Tree.split
            (Tree.witness (-133 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-7 / 24) true)
                  (Tree.split
                    (Tree.witness (4) true)
                    (Tree.witness (-24 / 17) false)))
                (Tree.witness (192 / 47) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 49) true)
                  (Tree.witness (-133 / 192) true))
                (Tree.witness (-133 / 192) true)))))
        (Tree.split
          (Tree.witness (-11 / 16) true)
          (Tree.split
            (Tree.witness (-17 / 24) true)
            (Tree.split
              (Tree.witness (-192 / 137) false)
              (Tree.witness (-45 / 64) true))))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-67 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-59 / 192) true)
                (Tree.split
                  (Tree.witness (-19 / 64) true)
                  (Tree.witness (-67 / 96) true)))
              (Tree.witness (-131 / 192) true)))
          (Tree.split
            (Tree.witness (-67 / 96) true)
            (Tree.split
              (Tree.witness (-19 / 64) true)
              (Tree.split
                (Tree.witness (-59 / 192) true)
                (Tree.witness (-67 / 96) true)))))
        (Tree.witness (-11 / 16) true))
      (Tree.witness (-67 / 96) true)))

private theorem cover5LLRRRRRRRRRRLRLRLRRLLLRRLLRLLL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (11 / 16), (23 / 32), (15 / 16), (31 / 32), (1 / 2), (17 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (11 / 16), (23 / 32), (15 / 16), (31 / 32), (1 / 2), (17 / 32)⟩ : Box) 0 cover5LLRRRRRRRRRRLRLRLRRLLLRRLLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRRRRLRLRLRRLLLRRLLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-5 / 16) true)
      (Tree.split
        (Tree.witness (192 / 49) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 49) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-29 / 96) true)
                  (Tree.witness (-131 / 192) true))
                (Tree.witness (-11 / 16) true)))
            (Tree.witness (-59 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-29 / 96) true)
                (Tree.witness (4) true))
              (Tree.split
                (Tree.witness (-19 / 64) true)
                (Tree.witness (192 / 49) true)))
            (Tree.witness (-5 / 16) true)))))
    (Tree.split
      (Tree.witness (-59 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 49) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-59 / 192) true)
                (Tree.witness (4) true))
              (Tree.split
                (Tree.witness (-29 / 96) true)
                (Tree.witness (-67 / 96) true)))
            (Tree.witness (-5 / 16) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-133 / 192) true)
            (Tree.split
              (Tree.witness (-59 / 192) true)
              (Tree.split
                (Tree.witness (-61 / 192) true)
                (Tree.witness (-133 / 192) true))))
          (Tree.split
            (Tree.witness (-11 / 16) true)
            (Tree.witness (-29 / 96) true))))))

private theorem cover5LLRRRRRRRRRRLRLRLRRLLLRRLLRLLR : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (11 / 16), (23 / 32), (15 / 16), (31 / 32), (17 / 32), (9 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (11 / 16), (23 / 32), (15 / 16), (31 / 32), (17 / 32), (9 / 16)⟩ : Box) 0 cover5LLRRRRRRRRRRLRLRLRRLLLRRLLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRRRRLRLRLRRLLLRRLLRLL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (11 / 16), (23 / 32), (15 / 16), (31 / 32), (1 / 2), (9 / 16)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (11 / 16), (23 / 32), (15 / 16), (31 / 32), (1 / 2), (9 / 16)⟩ : Box) 4 = (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (11 / 16), (23 / 32), (15 / 16), (31 / 32), (1 / 2), (17 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (11 / 16), (23 / 32), (15 / 16), (31 / 32), (1 / 2), (9 / 16)⟩ : Box) 4 = (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (11 / 16), (23 / 32), (15 / 16), (31 / 32), (17 / 32), (9 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (11 / 16), (23 / 32), (15 / 16), (31 / 32), (1 / 2), (9 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRRRRLRLRLRRLLLRRLLRLLL) (hr.symm ▸ cover5LLRRRRRRRRRRLRLRLRRLLLRRLLRLLR)

private def cover5LLRRRRRRRRRRLRLRLRRLLLRRLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 137) false)
              (Tree.split
                (Tree.witness (-7 / 24) true)
                (Tree.witness (-133 / 192) true)))
            (Tree.witness (-29 / 96) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 137) false)
              (Tree.witness (11 / 96) false))
            (Tree.witness (-29 / 96) true)))
        (Tree.witness (-192 / 137) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-24 / 17) false)
              (Tree.witness (-17 / 24) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-19 / 64) true)
                  (Tree.witness (-24 / 17) false))
                (Tree.witness (4) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-7 / 24) true)
                  (Tree.split
                    (Tree.witness (-131 / 192) true)
                    (Tree.split
                      (Tree.witness (-45 / 64) true)
                      (Tree.witness (-29 / 96) true))))
                (Tree.witness (-11 / 16) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-24 / 17) false)
              (Tree.witness (-45 / 64) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-19 / 64) true)
                (Tree.split
                  (Tree.witness (192 / 49) true)
                  (Tree.witness (-24 / 17) false)))
              (Tree.split
                (Tree.witness (-7 / 24) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 49) true)
                    (Tree.split
                      (Tree.witness (-45 / 64) true)
                      (Tree.witness (-19 / 64) true)))
                  (Tree.witness (-45 / 64) true))))))
        (Tree.witness (-24 / 17) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-133 / 192) true)
            (Tree.witness (-19 / 64) true))
          (Tree.witness (23 / 192) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-137 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-29 / 96) true)
                (Tree.witness (-45 / 64) true))
              (Tree.witness (-45 / 64) true)))
          (Tree.split
            (Tree.witness (-17 / 24) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-59 / 192) true)
                (Tree.witness (-67 / 96) true))
              (Tree.witness (-45 / 64) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-133 / 192) true)
          (Tree.split
            (Tree.witness (-23 / 32) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-7 / 24) true)
                  (Tree.witness (-45 / 64) true))
                (Tree.witness (-17 / 24) true))
              (Tree.witness (-17 / 24) true))))
        (Tree.witness (-137 / 192) true))))

private theorem cover5LLRRRRRRRRRRLRLRLRRLLLRRLLRLRL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (11 / 16), (23 / 32), (31 / 32), (1), (1 / 2), (17 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (11 / 16), (23 / 32), (31 / 32), (1), (1 / 2), (17 / 32)⟩ : Box) 0 cover5LLRRRRRRRRRRLRLRLRRLLLRRLLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRRRRLRLRLRRLLLRRLLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-5 / 16) true)
      (Tree.split
        (Tree.witness (-19 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-59 / 192) true)
                (Tree.witness (192 / 127) false))
              (Tree.split
                (Tree.witness (-29 / 96) true)
                (Tree.split
                  (Tree.witness (192 / 49) true)
                  (Tree.witness (-67 / 96) true))))
            (Tree.witness (-5 / 16) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 45) false)
              (Tree.split
                (Tree.witness (-59 / 192) true)
                (Tree.split
                  (Tree.witness (-7 / 24) true)
                  (Tree.witness (-11 / 16) true))))
            (Tree.witness (-5 / 16) true)))))
    (Tree.split
      (Tree.witness (-59 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-59 / 192) true)
                (Tree.witness (192 / 49) true))
              (Tree.split
                (Tree.witness (-59 / 192) true)
                (Tree.witness (-67 / 96) true)))
            (Tree.witness (-5 / 16) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-19 / 64) true)
              (Tree.split
                (Tree.witness (-59 / 192) true)
                (Tree.split
                  (Tree.witness (-19 / 64) true)
                  (Tree.witness (-45 / 64) true))))
            (Tree.witness (-5 / 16) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-19 / 64) true)
                (Tree.witness (-45 / 64) true))
              (Tree.witness (-45 / 64) true))
            (Tree.witness (-59 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-29 / 96) true)
                (Tree.witness (-67 / 96) true))
              (Tree.witness (-45 / 64) true))
            (Tree.witness (-59 / 192) true))))))

private theorem cover5LLRRRRRRRRRRLRLRLRRLLLRRLLRLRR : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (11 / 16), (23 / 32), (31 / 32), (1), (17 / 32), (9 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (11 / 16), (23 / 32), (31 / 32), (1), (17 / 32), (9 / 16)⟩ : Box) 0 cover5LLRRRRRRRRRRLRLRLRRLLLRRLLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRRRRLRLRLRRLLLRRLLRLR : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (11 / 16), (23 / 32), (31 / 32), (1), (1 / 2), (9 / 16)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (11 / 16), (23 / 32), (31 / 32), (1), (1 / 2), (9 / 16)⟩ : Box) 4 = (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (11 / 16), (23 / 32), (31 / 32), (1), (1 / 2), (17 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (11 / 16), (23 / 32), (31 / 32), (1), (1 / 2), (9 / 16)⟩ : Box) 4 = (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (11 / 16), (23 / 32), (31 / 32), (1), (17 / 32), (9 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (11 / 16), (23 / 32), (31 / 32), (1), (1 / 2), (9 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRRRRLRLRLRRLLLRRLLRLRL) (hr.symm ▸ cover5LLRRRRRRRRRRLRLRLRRLLLRRLLRLRR)


private theorem cover5LLRRRRRRRRRRLRLRLRRLLLRRLLRL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (11 / 16), (23 / 32), (15 / 16), (1), (1 / 2), (9 / 16)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (11 / 16), (23 / 32), (15 / 16), (1), (1 / 2), (9 / 16)⟩ : Box) 3 = (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (11 / 16), (23 / 32), (15 / 16), (31 / 32), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (11 / 16), (23 / 32), (15 / 16), (1), (1 / 2), (9 / 16)⟩ : Box) 3 = (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (11 / 16), (23 / 32), (31 / 32), (1), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (11 / 16), (23 / 32), (15 / 16), (1), (1 / 2), (9 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRRRRLRLRLRRLLLRRLLRLL) (hr.symm ▸ cover5LLRRRRRRRRRRLRLRLRRLLLRRLLRLR)

private def cover5LLRRRRRRRRRRLRLRLRRLLLRRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-32 / 23) false)
        (Tree.witness (-17 / 24) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-19 / 64) true)
            (Tree.witness (-32 / 23) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-24 / 17) false)
                (Tree.split
                  (Tree.witness (-24 / 17) false)
                  (Tree.split
                    (Tree.witness (-5 / 16) true)
                    (Tree.witness (4) true))))
              (Tree.split
                (Tree.witness (-192 / 137) false)
                (Tree.split
                  (Tree.witness (-24 / 17) false)
                  (Tree.split
                    (Tree.witness (-5 / 16) true)
                    (Tree.split
                      (Tree.witness (-29 / 96) true)
                      (Tree.witness (-133 / 192) true))))))
            (Tree.witness (-192 / 137) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-131 / 192) true)
                (Tree.witness (-31 / 96) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-19 / 64) true)
                  (Tree.witness (-67 / 96) true))
                (Tree.witness (-31 / 96) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-45 / 64) true)
                (Tree.witness (-5 / 16) true))
              (Tree.witness (-64 / 45) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-131 / 192) true)
              (Tree.split
                (Tree.witness (-17 / 24) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-5 / 16) true)
                    (Tree.witness (-67 / 96) true))
                  (Tree.witness (-67 / 96) true))))
            (Tree.witness (-45 / 64) true)))))
    (Tree.split
      (Tree.witness (-24 / 17) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-24 / 17) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 137) false)
                (Tree.witness (-19 / 64) true))
              (Tree.witness (-64 / 45) false))
            (Tree.witness (-32 / 23) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (-19 / 64) true)
            (Tree.witness (-24 / 17) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-17 / 24) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-5 / 16) true)
                    (Tree.witness (-133 / 192) true))
                  (Tree.witness (-67 / 96) true)))
              (Tree.split
                (Tree.witness (-17 / 24) true)
                (Tree.split
                  (Tree.witness (-19 / 64) true)
                  (Tree.witness (-133 / 192) true))))
            (Tree.witness (-67 / 96) true))))))

private theorem cover5LLRRRRRRRRRRLRLRLRRLLLRRLLRR : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (23 / 32), (3 / 4), (15 / 16), (1), (1 / 2), (9 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (23 / 32), (3 / 4), (15 / 16), (1), (1 / 2), (9 / 16)⟩ : Box) 3 cover5LLRRRRRRRRRRLRLRLRRLLLRRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRRRRLRLRLRRLLLRRLLR : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (11 / 16), (3 / 4), (15 / 16), (1), (1 / 2), (9 / 16)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (11 / 16), (3 / 4), (15 / 16), (1), (1 / 2), (9 / 16)⟩ : Box) 2 = (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (11 / 16), (23 / 32), (15 / 16), (1), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (11 / 16), (3 / 4), (15 / 16), (1), (1 / 2), (9 / 16)⟩ : Box) 2 = (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (23 / 32), (3 / 4), (15 / 16), (1), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (11 / 16), (3 / 4), (15 / 16), (1), (1 / 2), (9 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRRRRLRLRLRRLLLRRLLRL) (hr.symm ▸ cover5LLRRRRRRRRRRLRLRLRRLLLRRLLRR)


private theorem cover5LLRRRRRRRRRRLRLRLRRLLLRRLL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (15 / 16), (1), (1 / 2), (9 / 16)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (15 / 16), (1), (1 / 2), (9 / 16)⟩ : Box) 1 = (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (11 / 16), (3 / 4), (15 / 16), (1), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (15 / 16), (1), (1 / 2), (9 / 16)⟩ : Box) 1 = (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (11 / 16), (3 / 4), (15 / 16), (1), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (15 / 16), (1), (1 / 2), (9 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRRRRLRLRLRRLLLRRLLL) (hr.symm ▸ cover5LLRRRRRRRRRRLRLRLRRLLLRRLLR)

private def cover5LLRRRRRRRRRRLRLRLRRLLLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-29 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-45 / 64) true)
                  (Tree.witness (-5 / 16) true))
                (Tree.witness (7 / 64) false))
              (Tree.witness (-133 / 192) true)))
          (Tree.witness (5 / 48) false))
        (Tree.witness (-61 / 192) true))
      (Tree.split
        (Tree.witness (7 / 64) false)
        (Tree.witness (-61 / 192) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-131 / 192) true)
        (Tree.split
          (Tree.witness (-59 / 192) true)
          (Tree.split
            (Tree.witness (-31 / 96) true)
            (Tree.witness (-11 / 16) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-19 / 64) true)
              (Tree.witness (-45 / 64) true))
            (Tree.witness (-17 / 24) true))
          (Tree.witness (-17 / 24) true))
        (Tree.split
          (Tree.witness (-5 / 16) true)
          (Tree.split
            (Tree.witness (-31 / 96) true)
            (Tree.split
              (Tree.witness (-5 / 16) true)
              (Tree.witness (-45 / 64) true)))))))

private theorem cover5LLRRRRRRRRRRLRLRLRRLLLRRLRL : Exterior false true false (⟨(-3 / 32), (-1 / 16), (-1 / 4), (-7 / 32), (11 / 16), (3 / 4), (15 / 16), (1), (1 / 2), (9 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 32), (-1 / 16), (-1 / 4), (-7 / 32), (11 / 16), (3 / 4), (15 / 16), (1), (1 / 2), (9 / 16)⟩ : Box) 2 cover5LLRRRRRRRRRRLRLRLRRLLLRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRRRRLRLRLRRLLLRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-45 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-59 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-67 / 96) true)
                  (Tree.witness (-31 / 96) true))
                (Tree.split
                  (Tree.witness (-133 / 192) true)
                  (Tree.witness (-31 / 96) true))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-45 / 64) true)
                  (Tree.witness (-29 / 96) true))
                (Tree.split
                  (Tree.witness (-45 / 64) true)
                  (Tree.witness (-59 / 192) true)))
              (Tree.witness (-133 / 192) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-45 / 64) true)
                  (Tree.witness (-31 / 96) true))
                (Tree.witness (-29 / 96) true))
              (Tree.witness (-67 / 96) true))
            (Tree.witness (-45 / 64) true))))
      (Tree.split
        (Tree.witness (-133 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-29 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-67 / 96) true)
                  (Tree.witness (-59 / 192) true))
                (Tree.split
                  (Tree.witness (-133 / 192) true)
                  (Tree.witness (-5 / 16) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-137 / 192) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-61 / 192) true)
                      (Tree.witness (-17 / 24) true))
                    (Tree.witness (-17 / 24) true)))
                (Tree.split
                  (Tree.witness (-137 / 192) true)
                  (Tree.split
                    (Tree.witness (-29 / 96) true)
                    (Tree.witness (-17 / 24) true))))))
          (Tree.split
            (Tree.split
              (Tree.witness (-29 / 96) true)
              (Tree.split
                (Tree.witness (-133 / 192) true)
                (Tree.witness (5 / 48) false)))
            (Tree.witness (-67 / 96) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-139 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-11 / 16) true)
                (Tree.split
                  (Tree.witness (-17 / 24) true)
                  (Tree.witness (-61 / 192) true)))
              (Tree.witness (-17 / 24) true))
            (Tree.witness (-137 / 192) true))
          (Tree.witness (-137 / 192) true)))
      (Tree.split
        (Tree.witness (-139 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-17 / 24) true)
                  (Tree.witness (-61 / 192) true))
                (Tree.split
                  (Tree.witness (-17 / 24) true)
                  (Tree.witness (-61 / 192) true)))
              (Tree.witness (-45 / 64) true))
            (Tree.witness (-17 / 24) true))
          (Tree.witness (-137 / 192) true)))))

private theorem cover5LLRRRRRRRRRRLRLRLRRLLLRRLRR : Exterior false true false (⟨(-3 / 32), (-1 / 16), (-7 / 32), (-3 / 16), (11 / 16), (3 / 4), (15 / 16), (1), (1 / 2), (9 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 32), (-1 / 16), (-7 / 32), (-3 / 16), (11 / 16), (3 / 4), (15 / 16), (1), (1 / 2), (9 / 16)⟩ : Box) 2 cover5LLRRRRRRRRRRLRLRLRRLLLRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRRRRLRLRLRRLLLRRLR : Exterior false true false (⟨(-3 / 32), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (15 / 16), (1), (1 / 2), (9 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 32), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (15 / 16), (1), (1 / 2), (9 / 16)⟩ : Box) 1 = (⟨(-3 / 32), (-1 / 16), (-1 / 4), (-7 / 32), (11 / 16), (3 / 4), (15 / 16), (1), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 32), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (15 / 16), (1), (1 / 2), (9 / 16)⟩ : Box) 1 = (⟨(-3 / 32), (-1 / 16), (-7 / 32), (-3 / 16), (11 / 16), (3 / 4), (15 / 16), (1), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 32), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (15 / 16), (1), (1 / 2), (9 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRRRRLRLRLRRLLLRRLRL) (hr.symm ▸ cover5LLRRRRRRRRRRLRLRLRRLLLRRLRR)


private theorem cover5LLRRRRRRRRRRLRLRLRRLLLRRL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (15 / 16), (1), (1 / 2), (9 / 16)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (15 / 16), (1), (1 / 2), (9 / 16)⟩ : Box) 0 = (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (15 / 16), (1), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (15 / 16), (1), (1 / 2), (9 / 16)⟩ : Box) 0 = (⟨(-3 / 32), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (15 / 16), (1), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (15 / 16), (1), (1 / 2), (9 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRRRRLRLRLRRLLLRRLL) (hr.symm ▸ cover5LLRRRRRRRRRRLRLRLRRLLLRRLR)

private def cover5LLRRRRRRRRRRLRLRLRRLLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-65 / 192) true)
      (Tree.split
        (Tree.witness (-31 / 96) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-61 / 192) true)
              (Tree.split
                (Tree.witness (-1 / 3) true)
                (Tree.split
                  (Tree.witness (-61 / 192) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-5 / 16) true)
                        (Tree.witness (-67 / 96) true))
                      (Tree.witness (-1 / 3) true))
                    (Tree.witness (-5 / 16) true)))))
            (Tree.witness (-11 / 32) true))
          (Tree.witness (-5 / 16) true))))
    (Tree.split
      (Tree.witness (-65 / 192) true)
      (Tree.split
        (Tree.witness (-61 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-21 / 64) true)
                (Tree.split
                  (Tree.witness (-5 / 16) true)
                  (Tree.split
                    (Tree.witness (-65 / 96) true)
                    (Tree.split
                      (Tree.witness (-17 / 24) true)
                      (Tree.witness (-21 / 64) true)))))
              (Tree.split
                (Tree.witness (-21 / 64) true)
                (Tree.witness (-133 / 192) true)))
            (Tree.witness (-11 / 32) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-21 / 64) true)
                (Tree.split
                  (Tree.witness (-61 / 192) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-17 / 24) true)
                      (Tree.witness (-21 / 64) true))
                    (Tree.split
                      (Tree.witness (-45 / 64) true)
                      (Tree.witness (-21 / 64) true)))))
              (Tree.split
                (Tree.witness (-31 / 96) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-137 / 192) true)
                      (Tree.witness (-21 / 64) true))
                    (Tree.witness (-59 / 192) true))
                  (Tree.witness (-17 / 24) true))))
            (Tree.witness (-65 / 192) true))))))

private theorem cover5LLRRRRRRRRRRLRLRLRRLLLRRR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (15 / 16), (1), (9 / 16), (5 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (15 / 16), (1), (9 / 16), (5 / 8)⟩ : Box) 0 cover5LLRRRRRRRRRRLRLRLRRLLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRRRRLRLRLRRLLLRR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (15 / 16), (1), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (15 / 16), (1), (1 / 2), (5 / 8)⟩ : Box) 4 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (15 / 16), (1), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (15 / 16), (1), (1 / 2), (5 / 8)⟩ : Box) 4 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (15 / 16), (1), (9 / 16), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (15 / 16), (1), (1 / 2), (5 / 8)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRRRRLRLRLRRLLLRRL) (hr.symm ▸ cover5LLRRRRRRRRRRLRLRLRRLLLRRR)


private theorem cover5LLRRRRRRRRRRLRLRLRRLLLR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 3 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (7 / 8), (15 / 16), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 3 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (15 / 16), (1), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRRRRLRLRLRRLLLRL) (hr.symm ▸ cover5LLRRRRRRRRRRLRLRLRRLLLRR)

public theorem cover5LLRRRRRRRRRRLRLRLRRLLLR_checked : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) := cover5LLRRRRRRRRRRLRLRLRRLLLR

end CFM.Six.PhaseCover
