module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover2RRLRRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (187 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (12 / 11) false)
                    (Tree.split
                      (Tree.witness (47 / 48) false)
                      (Tree.witness (-23 / 48) true)))
                  (Tree.witness (-50000000 / 38852541) true))
                (Tree.witness (-192 / 167) true))
              (Tree.witness (89 / 96) false)))
          (Tree.split
            (Tree.witness (32 / 29) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (1) false)
                      (Tree.witness (-31 / 64) true))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-5 / 64) false)
                        (Tree.witness (-47 / 96) true))
                      (Tree.witness (-47 / 96) true)))
                  (Tree.witness (-64 / 55) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-96 / 83) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-5 / 48) false)
                        (Tree.witness (185 / 192) false))
                      (Tree.witness (-11 / 96) false)))
                  (Tree.witness (-48 / 43) true)))
              (Tree.witness (89 / 96) false))))
        (Tree.split
          (Tree.witness (191 / 192) false)
          (Tree.split
            (Tree.witness (61 / 64) false)
            (Tree.split
              (Tree.witness (-64 / 57) true)
              (Tree.witness (169 / 192) false)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (63 / 64) false)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) true)
              (Tree.witness (15 / 16) false)))
          (Tree.split
            (Tree.witness (192 / 175) false)
            (Tree.split
              (Tree.witness (-96 / 85) true)
              (Tree.witness (91 / 96) false))))
        (Tree.split
          (Tree.split
            (Tree.witness (61 / 64) false)
            (Tree.witness (-50000000 / 38852541) true))
          (Tree.split
            (Tree.witness (31 / 32) false)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) true)
              (Tree.witness (43 / 48) false))))))
    (Tree.witness (43 / 48) false))

private theorem cover2RRLRRRRLL : Exterior true false true (⟨(1 / 2), (1), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (1), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 4 cover2RRLRRRRLLTree (by decide +kernel)

private def cover2RRLRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) true)
              (Tree.witness (-47 / 96) true))
            (Tree.witness (-1 / 2) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-3 / 32) false)
              (Tree.witness (-33 / 64) true))
            (Tree.witness (-49 / 96) true)))
        (Tree.split
          (Tree.witness (-50000000 / 38852541) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) true)
              (Tree.witness (89 / 96) false))
            (Tree.witness (-91 / 192) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-25 / 48) true)
                  (Tree.witness (-50000000 / 38852541) true))
                (Tree.split
                  (Tree.witness (-47 / 96) true)
                  (Tree.witness (-50000000 / 38852541) true))))
            (Tree.witness (-23 / 48) true)))
        (Tree.witness (-50000000 / 38852541) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15 / 16) false)
          (Tree.witness (-107 / 192) true))
        (Tree.witness (169 / 192) false))
      (Tree.split
        (Tree.split
          (Tree.witness (185 / 192) false)
          (Tree.split
            (Tree.witness (43 / 48) false)
            (Tree.witness (-107 / 192) true)))
        (Tree.witness (173 / 192) false))))

private theorem cover2RRLRRRRLR : Exterior true false true (⟨(1 / 2), (1), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (1), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) 4 cover2RRLRRRRLRTree (by decide +kernel)


private theorem cover2RRLRRRRL : Exterior true false true (⟨(1 / 2), (1), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(1 / 2), (1), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(1 / 2), (1), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (1), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover2RRLRRRRLL) (hr.symm ▸ cover2RRLRRRRLR)

private def cover2RRLRRRRRLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (48 / 43) false)
            (Tree.split
              (Tree.witness (-64 / 61) true)
              (Tree.witness (91 / 96) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.witness (63 / 64) false))
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.split
                (Tree.witness (48 / 47) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (187 / 192) false)
                    (Tree.witness (-24 / 23) true))
                  (Tree.witness (191 / 192) false))))))
        (Tree.split
          (Tree.witness (24 / 23) false)
          (Tree.split
            (Tree.witness (-96 / 95) true)
            (Tree.witness (-96 / 91) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (48 / 7) false)
            (Tree.split
              (Tree.witness (-192 / 191) true)
              (Tree.witness (31 / 32) false)))
          (Tree.split
            (Tree.witness (-64 / 63) true)
            (Tree.witness (-192 / 181) true)))
        (Tree.witness (-96 / 91) true)))
    (Tree.witness (61 / 64) false))

private theorem cover2RRLRRRRRLLLLLL : Exterior true false true (⟨(1 / 2), (3 / 4), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (3 / 4), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 2)⟩ : Box) 4 cover2RRLRRRRRLLLLLLTree (by decide +kernel)

private def cover2RRLRRRRRLLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 59) true)
              (Tree.witness (95 / 96) false))
            (Tree.witness (-3 / 32) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 185) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-53 / 96) true)
                  (Tree.split
                    (Tree.witness (185 / 192) false)
                    (Tree.witness (-192 / 175) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-17 / 32) true)
                    (Tree.witness (-192 / 175) true))
                  (Tree.witness (-12 / 11) true))))
            (Tree.split
              (Tree.witness (-23 / 192) false)
              (Tree.witness (-33 / 64) true))))
        (Tree.witness (-192 / 167) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-11 / 96) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-97 / 192) true)
                    (Tree.witness (-96 / 85) true))
                  (Tree.witness (187 / 192) false))
                (Tree.witness (-3 / 32) false)))
            (Tree.witness (-23 / 192) false))
          (Tree.witness (-192 / 169) true))
        (Tree.witness (-32 / 29) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-109 / 192) true)
        (Tree.witness (89 / 96) false))
      (Tree.split
        (Tree.split
          (Tree.witness (185 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-109 / 192) true)
                (Tree.split
                  (Tree.witness (-37 / 64) true)
                  (Tree.witness (91 / 96) false)))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-107 / 192) true)))
        (Tree.split
          (Tree.witness (175 / 192) false)
          (Tree.split
            (Tree.witness (89 / 96) false)
            (Tree.split
              (Tree.witness (-192 / 163) true)
              (Tree.witness (-9 / 16) true)))))))

private theorem cover2RRLRRRRRLLLLLR : Exterior true false true (⟨(1 / 2), (3 / 4), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (3 / 4), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) 4 cover2RRLRRRRRLLLLLRTree (by decide +kernel)


private theorem cover2RRLRRRRRLLLLL : Exterior true false true (⟨(1 / 2), (3 / 4), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (3 / 4), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 = (⟨(1 / 2), (3 / 4), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (3 / 4), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 = (⟨(1 / 2), (3 / 4), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (3 / 4), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover2RRLRRRRRLLLLLL) (hr.symm ▸ cover2RRLRRRRRLLLLLR)

private def cover2RRLRRRRRLLLLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-96 / 95) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (-43 / 48) true))
        (Tree.split
          (Tree.witness (61 / 64) false)
          (Tree.witness (-185 / 192) true)))
      (Tree.witness (96 / 17) false)))

private theorem cover2RRLRRRRRLLLLRL : Exterior true false true (⟨(1 / 2), (3 / 4), (1 / 2), (3 / 4), (-1 / 4), (0), (0), (1 / 4), (0), (1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (3 / 4), (1 / 2), (3 / 4), (-1 / 4), (0), (0), (1 / 4), (0), (1 / 2)⟩ : Box) 4 cover2RRLRRRRRLLLLRLTree (by decide +kernel)

private def cover2RRLRRRRRLLLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 175) true)
          (Tree.split
            (Tree.witness (-7 / 64) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-35 / 64) true)
                (Tree.witness (-192 / 175) true))
              (Tree.witness (-32 / 29) true))))
        (Tree.witness (-32 / 31) true))
      (Tree.witness (-16 / 15) true))
    (Tree.witness (-192 / 179) true))

private theorem cover2RRLRRRRRLLLLRRL : Exterior true false true (⟨(1 / 2), (3 / 4), (1 / 2), (3 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (3 / 4), (1 / 2), (3 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 0 cover2RRLRRRRRLLLLRRLTree (by decide +kernel)

private def cover2RRLRRRRRLLLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-7 / 12) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-64 / 61) true))
            (Tree.witness (-64 / 61) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-64 / 61) true)))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-64 / 59) true)))
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-37 / 64) true)
                (Tree.witness (-32 / 29) true))
              (Tree.witness (59 / 64) false))
            (Tree.witness (-48 / 43) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-37 / 64) true)
              (Tree.witness (-192 / 163) true))
            (Tree.witness (-64 / 55) true))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 191) true)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-192 / 179) true))))
        (Tree.split
          (Tree.witness (-64 / 59) true)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-192 / 181) true))))))))

private theorem cover2RRLRRRRRLLLLRRRL : Exterior true false true (⟨(1 / 2), (5 / 8), (1 / 2), (3 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (5 / 8), (1 / 2), (3 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) 1 cover2RRLRRRRRLLLLRRRLTree (by decide +kernel)

private def cover2RRLRRRRRLLLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-96 / 85) true))
            (Tree.witness (6) false))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-192 / 163) true))
            (Tree.split
              (Tree.witness (-7 / 12) true)
              (Tree.witness (-96 / 85) true)))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.witness (192 / 35) false)
        (Tree.split
          (Tree.witness (-192 / 175) true)
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 179) true)
          (Tree.witness (175 / 192) false))
        (Tree.split
          (Tree.witness (-48 / 43) true)
          (Tree.split
            (Tree.witness (-29 / 48) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (59 / 64) false)))))
      (Tree.split
        (Tree.witness (-192 / 181) true)
        (Tree.split
          (Tree.witness (-192 / 187) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-32 / 29) true))
            (Tree.witness (25000000 / 5300587) false))))))

private theorem cover2RRLRRRRRLLLLRRRR : Exterior true false true (⟨(5 / 8), (3 / 4), (1 / 2), (3 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(5 / 8), (3 / 4), (1 / 2), (3 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) 1 cover2RRLRRRRRLLLLRRRRTree (by decide +kernel)


private theorem cover2RRLRRRRRLLLLRRR : Exterior true false true (⟨(1 / 2), (3 / 4), (1 / 2), (3 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (3 / 4), (1 / 2), (3 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) 0 = (⟨(1 / 2), (5 / 8), (1 / 2), (3 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (3 / 4), (1 / 2), (3 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) 0 = (⟨(5 / 8), (3 / 4), (1 / 2), (3 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (3 / 4), (1 / 2), (3 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover2RRLRRRRRLLLLRRRL) (hr.symm ▸ cover2RRLRRRRRLLLLRRRR)


private theorem cover2RRLRRRRRLLLLRR : Exterior true false true (⟨(1 / 2), (3 / 4), (1 / 2), (3 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (3 / 4), (1 / 2), (3 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) 4 = (⟨(1 / 2), (3 / 4), (1 / 2), (3 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (3 / 4), (1 / 2), (3 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) 4 = (⟨(1 / 2), (3 / 4), (1 / 2), (3 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (3 / 4), (1 / 2), (3 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover2RRLRRRRRLLLLRRL) (hr.symm ▸ cover2RRLRRRRRLLLLRRR)


private theorem cover2RRLRRRRRLLLLR : Exterior true false true (⟨(1 / 2), (3 / 4), (1 / 2), (3 / 4), (-1 / 4), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (3 / 4), (1 / 2), (3 / 4), (-1 / 4), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 = (⟨(1 / 2), (3 / 4), (1 / 2), (3 / 4), (-1 / 4), (0), (0), (1 / 4), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (3 / 4), (1 / 2), (3 / 4), (-1 / 4), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 = (⟨(1 / 2), (3 / 4), (1 / 2), (3 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (3 / 4), (1 / 2), (3 / 4), (-1 / 4), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover2RRLRRRRRLLLLRL) (hr.symm ▸ cover2RRLRRRRRLLLLRR)


private theorem cover2RRLRRRRRLLLL : Exterior true false true (⟨(1 / 2), (3 / 4), (1 / 2), (3 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (3 / 4), (1 / 2), (3 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 = (⟨(1 / 2), (3 / 4), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (3 / 4), (1 / 2), (3 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 = (⟨(1 / 2), (3 / 4), (1 / 2), (3 / 4), (-1 / 4), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (3 / 4), (1 / 2), (3 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover2RRLRRRRRLLLLL) (hr.symm ▸ cover2RRLRRRRRLLLLR)

private def cover2RRLRRRRRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (185 / 192) false)
              (Tree.witness (-64 / 63) true))
            (Tree.witness (-24 / 23) true))
          (Tree.witness (-192 / 187) true))
        (Tree.witness (11 / 12) false))
      (Tree.split
        (Tree.witness (-192 / 173) true)
        (Tree.witness (59 / 64) false)))
    (Tree.split
      (Tree.split
        (Tree.witness (-1) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (179 / 192) false)
              (Tree.witness (-1) true))
            (Tree.split
              (Tree.witness (59 / 64) false)
              (Tree.witness (-1) true)))
          (Tree.witness (6) false)))
      (Tree.split
        (Tree.witness (-192 / 185) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (89 / 96) false)
                (Tree.split
                  (Tree.witness (-96 / 85) true)
                  (Tree.witness (55 / 64) false)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (179 / 192) false))
                (Tree.split
                  (Tree.witness (-192 / 185) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-115 / 192) true)
                        (Tree.witness (-96 / 89) true))
                      (Tree.witness (173 / 192) false))
                    (Tree.witness (-192 / 173) true)))))
            (Tree.split
              (Tree.split
                (Tree.witness (43 / 48) false)
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.witness (161 / 192) false)))
              (Tree.witness (-192 / 173) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 187) true)
                  (Tree.witness (169 / 192) false))
                (Tree.witness (-32 / 27) true))
              (Tree.witness (-192 / 179) true))
            (Tree.witness (-96 / 85) true))))))

private theorem cover2RRLRRRRRLLLR : Exterior true false true (⟨(1 / 2), (3 / 4), (3 / 4), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (3 / 4), (3 / 4), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 cover2RRLRRRRRLLLRTree (by decide +kernel)


private theorem cover2RRLRRRRRLLL : Exterior true false true (⟨(1 / 2), (3 / 4), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (3 / 4), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 = (⟨(1 / 2), (3 / 4), (1 / 2), (3 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (3 / 4), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 = (⟨(1 / 2), (3 / 4), (3 / 4), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (3 / 4), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover2RRLRRRRRLLLL) (hr.symm ▸ cover2RRLRRRRRLLLR)

private def cover2RRLRRRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 9) false)
          (Tree.witness (31 / 32) false))
        (Tree.split
          (Tree.witness (-48 / 43) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15 / 16) false)
                  (Tree.split
                    (Tree.witness (-23 / 192) false)
                    (Tree.witness (-9 / 16) true)))
                (Tree.split
                  (Tree.witness (16 / 3) false)
                  (Tree.split
                    (Tree.witness (-25 / 192) false)
                    (Tree.witness (-7 / 12) true))))
              (Tree.split
                (Tree.witness (89 / 96) false)
                (Tree.split
                  (Tree.witness (91 / 96) false)
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) true)
                    (Tree.witness (43 / 48) false)))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (181 / 192) false)
                  (Tree.split
                    (Tree.witness (-13 / 96) false)
                    (Tree.witness (175 / 192) false)))
                (Tree.witness (192 / 35) false))
              (Tree.split
                (Tree.witness (15 / 16) false)
                (Tree.witness (192 / 35) false))))))
      (Tree.split
        (Tree.witness (192 / 31) false)
        (Tree.split
          (Tree.witness (-24 / 23) true)
          (Tree.witness (192 / 37) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 191) true)
          (Tree.witness (89 / 96) false))
        (Tree.split
          (Tree.witness (-50000000 / 38852541) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (43 / 48) false)
                (Tree.split
                  (Tree.witness (175 / 192) false)
                  (Tree.witness (-50000000 / 38852541) true)))
              (Tree.witness (-50000000 / 38852541) true))
            (Tree.witness (-192 / 167) true))))
      (Tree.split
        (Tree.witness (-48 / 47) true)
        (Tree.witness (-48 / 43) true))))

private theorem cover2RRLRRRRRLLR : Exterior true false true (⟨(3 / 4), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(3 / 4), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 cover2RRLRRRRRLLRTree (by decide +kernel)


private theorem cover2RRLRRRRRLL : Exterior true false true (⟨(1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(1 / 2), (3 / 4), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(3 / 4), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover2RRLRRRRRLLL) (hr.symm ▸ cover2RRLRRRRRLLR)

private def cover2RRLRRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (57 / 64) false)
        (Tree.witness (-31 / 48) true))
      (Tree.witness (175 / 192) false))
    (Tree.split
      (Tree.split
        (Tree.witness (29 / 32) false)
        (Tree.split
          (Tree.split
            (Tree.witness (16 / 3) false)
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (25000000 / 5300587) false)))
              (Tree.witness (25000000 / 5300587) false))
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.split
        (Tree.witness (7 / 8) false)
        (Tree.split
          (Tree.witness (89 / 96) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (55 / 64) false)
                  (Tree.witness (25000000 / 5300587) false))
                (Tree.witness (85 / 96) false))
              (Tree.witness (25000000 / 5300587) false))
            (Tree.witness (27 / 32) false))))))

private theorem cover2RRLRRRRRLR : Exterior true false true (⟨(1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 0 cover2RRLRRRRRLRTree (by decide +kernel)


private theorem cover2RRLRRRRRL : Exterior true false true (⟨(1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover2RRLRRRRRLL) (hr.symm ▸ cover2RRLRRRRRLR)

private def cover2RRLRRRRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-11 / 96) false)
        (Tree.split
          (Tree.witness (-107 / 192) true)
          (Tree.split
            (Tree.witness (-109 / 192) true)
            (Tree.split
              (Tree.witness (-103 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.witness (-7 / 12) true))
                (Tree.witness (-9 / 16) true))))))
      (Tree.witness (-97 / 192) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-25 / 192) false)
              (Tree.witness (-192 / 163) true))
            (Tree.witness (-96 / 83) true))
          (Tree.witness (-25 / 192) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-55 / 96) true)
            (Tree.split
              (Tree.witness (-13 / 24) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 83) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-109 / 192) true)
                    (Tree.witness (-50000000 / 38852541) true))
                  (Tree.witness (-60607241 / 100000000) true)))))
          (Tree.split
            (Tree.split
              (Tree.witness (-55 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 163) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-109 / 192) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.witness (-113 / 192) true))
                (Tree.witness (-35 / 64) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-96 / 83) true))
                    (Tree.witness (-64 / 55) true)))
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.witness (-113 / 192) true)))))))
      (Tree.split
        (Tree.witness (-5 / 32) false)
        (Tree.witness (-35 / 64) true))))

private theorem cover2RRLRRRRRRLLL : Exterior true false true (⟨(1 / 2), (3 / 4), (1 / 2), (3 / 4), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (3 / 4), (1 / 2), (3 / 4), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 2 cover2RRLRRRRRRLLLTree (by decide +kernel)

private def cover2RRLRRRRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-101 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 53) true)
                  (Tree.witness (-55 / 96) true))
                (Tree.witness (-107 / 192) true)))
            (Tree.split
              (Tree.witness (7 / 8) false)
              (Tree.split
                (Tree.witness (7 / 8) false)
                (Tree.witness (-49 / 96) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) true)
              (Tree.witness (-96 / 77) true))
            (Tree.witness (-50000000 / 38852541) true))))
      (Tree.split
        (Tree.witness (-50000000 / 38852541) true)
        (Tree.witness (-101 / 192) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.witness (85 / 96) false))
                (Tree.witness (-101 / 192) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-7 / 12) true)
                      (Tree.witness (-192 / 161) true))
                    (Tree.witness (-64 / 55) true)))
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.split
                    (Tree.witness (-113 / 192) true)
                    (Tree.witness (-50000000 / 38852541) true)))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.witness (27 / 32) false))
                (Tree.witness (-50000000 / 38852541) true))
              (Tree.witness (-50000000 / 38852541) true)))
          (Tree.witness (-50000000 / 38852541) true)))
      (Tree.split
        (Tree.witness (-50000000 / 38852541) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-55 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-37 / 64) true)))
            (Tree.split
              (Tree.witness (-103 / 192) true)
              (Tree.witness (-50000000 / 38852541) true)))
          (Tree.witness (-50000000 / 38852541) true)))))

private theorem cover2RRLRRRRRRLLR : Exterior true false true (⟨(1 / 2), (3 / 4), (3 / 4), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (3 / 4), (3 / 4), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 2 cover2RRLRRRRRRLLRTree (by decide +kernel)


private theorem cover2RRLRRRRRRLL : Exterior true false true (⟨(1 / 2), (3 / 4), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (3 / 4), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 1 = (⟨(1 / 2), (3 / 4), (1 / 2), (3 / 4), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (3 / 4), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 1 = (⟨(1 / 2), (3 / 4), (3 / 4), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (3 / 4), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover2RRLRRRRRRLLL) (hr.symm ▸ cover2RRLRRRRRRLLR)

private def cover2RRLRRRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-35 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) true)
                    (Tree.witness (-103 / 192) true))
                  (Tree.witness (-50000000 / 38852541) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) true)
                    (Tree.split
                      (Tree.witness (-109 / 192) true)
                      (Tree.witness (-50000000 / 38852541) true)))
                  (Tree.witness (-50000000 / 38852541) true))))
            (Tree.witness (-25 / 192) false)))
        (Tree.witness (-31 / 192) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-9 / 64) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) true)
                    (Tree.witness (25000000 / 5300587) false))
                  (Tree.witness (-11 / 64) false)))
              (Tree.witness (-96 / 77) true))
            (Tree.split
              (Tree.witness (-31 / 192) false)
              (Tree.witness (-50000000 / 38852541) true))))
        (Tree.witness (-11 / 64) false)))
    (Tree.witness (-50000000 / 38852541) true))

private theorem cover2RRLRRRRRRLR : Exterior true false true (⟨(3 / 4), (1), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(3 / 4), (1), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 1 cover2RRLRRRRRRLRTree (by decide +kernel)


private theorem cover2RRLRRRRRRL : Exterior true false true (⟨(1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 0 = (⟨(1 / 2), (3 / 4), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 0 = (⟨(3 / 4), (1), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover2RRLRRRRRRLL) (hr.symm ▸ cover2RRLRRRRRRLR)

private def cover2RRLRRRRRRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-29 / 48) true)
    (Tree.split
      (Tree.split
        (Tree.witness (5 / 6) false)
        (Tree.witness (-7 / 12) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (167 / 192) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-50000000 / 38852541) true)))
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.split
                (Tree.witness (5 / 6) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) true)
                    (Tree.witness (13 / 16) false))
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) true)
                    (Tree.witness (-60607241 / 100000000) true))))))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true)))))
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover2RRLRRRRRRRL : Exterior true false true (⟨(1 / 2), (3 / 4), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (3 / 4), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 1 cover2RRLRRRRRRRLTree (by decide +kernel)

private def cover2RRLRRRRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-37 / 64) true)
            (Tree.split
              (Tree.witness (-113 / 192) true)
              (Tree.witness (29 / 32) false)))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-113 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (192 / 41) false)
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) false)
                  (Tree.witness (-115 / 192) true))
                (Tree.witness (25000000 / 5300587) false))))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (83 / 96) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-107 / 192) true)
            (Tree.witness (-96 / 71) true))
          (Tree.witness (13 / 16) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (167 / 192) false)
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) true)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.split
                  (Tree.witness (192 / 41) false)
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) true)
                    (Tree.witness (-60607241 / 100000000) true))))
              (Tree.split
                (Tree.witness (55 / 64) false)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) false)
                  (Tree.witness (-50000000 / 38852541) true))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) false)
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) true)
                    (Tree.witness (27 / 32) false)))
                (Tree.witness (25000000 / 5300587) false))
              (Tree.witness (-50000000 / 38852541) true)))
          (Tree.witness (163 / 192) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-7 / 12) true)
              (Tree.witness (-4 / 3) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-31 / 192) false)
                (Tree.witness (-4 / 3) true))
              (Tree.witness (-50000000 / 38852541) true)))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (5 / 6) false)
                  (Tree.witness (-60607241 / 100000000) true)))))))))

private theorem cover2RRLRRRRRRRR : Exterior true false true (⟨(3 / 4), (1), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) :=
  check_sound true false true (⟨(3 / 4), (1), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 1 cover2RRLRRRRRRRRTree (by decide +kernel)


private theorem cover2RRLRRRRRRR : Exterior true false true (⟨(1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 0 = (⟨(1 / 2), (3 / 4), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 0 = (⟨(3 / 4), (1), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 0 (hl.symm ▸ cover2RRLRRRRRRRL) (hr.symm ▸ cover2RRLRRRRRRRR)


private theorem cover2RRLRRRRRR : Exterior true false true (⟨(1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) 4 = (⟨(1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) 4 = (⟨(1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover2RRLRRRRRRL) (hr.symm ▸ cover2RRLRRRRRRR)


private theorem cover2RRLRRRRR : Exterior true false true (⟨(1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover2RRLRRRRRL) (hr.symm ▸ cover2RRLRRRRRR)


private theorem cover2RRLRRRR : Exterior true false true (⟨(1 / 2), (1), (1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(1 / 2), (1), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (1), (1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover2RRLRRRRL) (hr.symm ▸ cover2RRLRRRRR)

public theorem cover2RRLRRRR_checked : Exterior true false true (⟨(1 / 2), (1), (1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := cover2RRLRRRR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRRLTree : Tree :=
  (Tree.witness (-17 / 64) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-99 / 256), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-99 / 256), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.witness (-17 / 64) true)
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
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (15679283 / 100000000) false)))))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRRRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-60607241 / 100000000) true)))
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
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true)))))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-1638027 / 6250000) true))))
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
          (Tree.witness (192 / 41) true))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRRRRLLL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (33 / 128), (67 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRRRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRRRRLLRTree : Tree :=
  (Tree.split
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
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRRRRLLR : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-89 / 512), (-11 / 64), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (33 / 128), (67 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRRRRLL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (33 / 128), (67 / 256)⟩ : Box) 0 = (⟨(-45 / 256), (-89 / 512), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (33 / 128), (67 / 256)⟩ : Box) 0 = (⟨(-89 / 512), (-11 / 64), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (33 / 128), (67 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRRRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRRRRLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRRRRLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (67 / 256), (17 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRRRRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (33 / 128), (17 / 64)⟩ : Box) 4 = (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (33 / 128), (17 / 64)⟩ : Box) 4 = (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (33 / 128), (17 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRRRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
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
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-60607241 / 100000000) true))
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
                (Tree.witness (-1638027 / 6250000) true)))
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
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRRRRRLLL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-99 / 256), (-197 / 512), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-99 / 256), (-197 / 512), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRRRRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRRRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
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
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.witness (-1638027 / 6250000) true))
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
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (15679283 / 100000000) false))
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
            (Tree.witness (-17 / 64) true)
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true)))))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-60607241 / 100000000) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRRRRRLLR : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-197 / 512), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-197 / 512), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRRRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRRRRRLL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-89 / 512), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) 1 = (⟨(-45 / 256), (-89 / 512), (-99 / 256), (-197 / 512), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-89 / 512), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) 1 = (⟨(-45 / 256), (-89 / 512), (-197 / 512), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-89 / 512), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRRRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRRRRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRRRRRLRTree : Tree :=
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
          (Tree.witness (-1638027 / 6250000) true))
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
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (15679283 / 100000000) false))))
            (Tree.witness (15679283 / 100000000) false))))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRRRRRLR : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-89 / 512), (-11 / 64), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRRRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRRRRRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) 0 = (⟨(-45 / 256), (-89 / 512), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) 0 = (⟨(-89 / 512), (-11 / 64), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRRRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRRRRRRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRRRRRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (67 / 256), (17 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRRRRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 4 = (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 4 = (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRRRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 3 = (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 3 = (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 2 = (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 2 = (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 1 = (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-99 / 256), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 1 = (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRRR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRR_checked : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRR
private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 41) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (192 / 41) true))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (192 / 41) true)))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.witness (-48 / 37) false))
                (Tree.witness (-48 / 37) false))
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.witness (-48 / 37) false))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.witness (192 / 41) true)
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.witness (192 / 41) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLLLLLLL : Exterior false true false (⟨(-45 / 256), (-179 / 1024), (-95 / 256), (-189 / 512), (67 / 128), (269 / 512), (77 / 128), (309 / 512), (35 / 128), (141 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-179 / 1024), (-95 / 256), (-189 / 512), (67 / 128), (269 / 512), (77 / 128), (309 / 512), (35 / 128), (141 / 512)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLLLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLLLLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (192 / 41) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (192 / 41) true)))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.witness (15679283 / 100000000) false))))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-59 / 96) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-48 / 37) false)
                    (Tree.witness (-59 / 96) true))
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-48 / 37) false))
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.witness (-59 / 96) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-59 / 96) true)
                (Tree.witness (29 / 192) false))
              (Tree.witness (-59 / 96) true))
            (Tree.witness (-59 / 96) true)))
        (Tree.witness (-17 / 64) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-48 / 37) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-59 / 96) true)
                  (Tree.witness (192 / 41) true))
                (Tree.witness (29 / 192) false))
              (Tree.witness (-59 / 96) true)))
          (Tree.witness (29 / 192) false))
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLLLLLLRL : Exterior false true false (⟨(-179 / 1024), (-89 / 512), (-95 / 256), (-379 / 1024), (67 / 128), (269 / 512), (77 / 128), (309 / 512), (35 / 128), (141 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-179 / 1024), (-89 / 512), (-95 / 256), (-379 / 1024), (67 / 128), (269 / 512), (77 / 128), (309 / 512), (35 / 128), (141 / 512)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLLLLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLLLLLLRRTree : Tree :=
  (Tree.split
    (Tree.witness (192 / 41) true)
    (Tree.split
      (Tree.split
        (Tree.witness (-59 / 96) true)
        (Tree.witness (192 / 41) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.witness (-59 / 96) true))
            (Tree.witness (-59 / 96) true))
          (Tree.witness (-59 / 96) true))
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.witness (-59 / 96) true)
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.witness (192 / 41) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLLLLLLRR : Exterior false true false (⟨(-179 / 1024), (-89 / 512), (-379 / 1024), (-189 / 512), (67 / 128), (269 / 512), (77 / 128), (309 / 512), (35 / 128), (141 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-179 / 1024), (-89 / 512), (-379 / 1024), (-189 / 512), (67 / 128), (269 / 512), (77 / 128), (309 / 512), (35 / 128), (141 / 512)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLLLLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLLLLLLR : Exterior false true false (⟨(-179 / 1024), (-89 / 512), (-95 / 256), (-189 / 512), (67 / 128), (269 / 512), (77 / 128), (309 / 512), (35 / 128), (141 / 512)⟩ : Box) := by
  have hl : left (⟨(-179 / 1024), (-89 / 512), (-95 / 256), (-189 / 512), (67 / 128), (269 / 512), (77 / 128), (309 / 512), (35 / 128), (141 / 512)⟩ : Box) 1 = (⟨(-179 / 1024), (-89 / 512), (-95 / 256), (-379 / 1024), (67 / 128), (269 / 512), (77 / 128), (309 / 512), (35 / 128), (141 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-179 / 1024), (-89 / 512), (-95 / 256), (-189 / 512), (67 / 128), (269 / 512), (77 / 128), (309 / 512), (35 / 128), (141 / 512)⟩ : Box) 1 = (⟨(-179 / 1024), (-89 / 512), (-379 / 1024), (-189 / 512), (67 / 128), (269 / 512), (77 / 128), (309 / 512), (35 / 128), (141 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-179 / 1024), (-89 / 512), (-95 / 256), (-189 / 512), (67 / 128), (269 / 512), (77 / 128), (309 / 512), (35 / 128), (141 / 512)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLLLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLLLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLLLLLL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-189 / 512), (67 / 128), (269 / 512), (77 / 128), (309 / 512), (35 / 128), (141 / 512)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-189 / 512), (67 / 128), (269 / 512), (77 / 128), (309 / 512), (35 / 128), (141 / 512)⟩ : Box) 0 = (⟨(-45 / 256), (-179 / 1024), (-95 / 256), (-189 / 512), (67 / 128), (269 / 512), (77 / 128), (309 / 512), (35 / 128), (141 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-189 / 512), (67 / 128), (269 / 512), (77 / 128), (309 / 512), (35 / 128), (141 / 512)⟩ : Box) 0 = (⟨(-179 / 1024), (-89 / 512), (-95 / 256), (-189 / 512), (67 / 128), (269 / 512), (77 / 128), (309 / 512), (35 / 128), (141 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-189 / 512), (67 / 128), (269 / 512), (77 / 128), (309 / 512), (35 / 128), (141 / 512)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLLLLLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLLLLLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLLLLLR : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-189 / 512), (67 / 128), (269 / 512), (77 / 128), (309 / 512), (141 / 512), (71 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-189 / 512), (67 / 128), (269 / 512), (77 / 128), (309 / 512), (141 / 512), (71 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLLLLL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-189 / 512), (67 / 128), (269 / 512), (77 / 128), (309 / 512), (35 / 128), (71 / 256)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-189 / 512), (67 / 128), (269 / 512), (77 / 128), (309 / 512), (35 / 128), (71 / 256)⟩ : Box) 4 = (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-189 / 512), (67 / 128), (269 / 512), (77 / 128), (309 / 512), (35 / 128), (141 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-189 / 512), (67 / 128), (269 / 512), (77 / 128), (309 / 512), (35 / 128), (71 / 256)⟩ : Box) 4 = (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-189 / 512), (67 / 128), (269 / 512), (77 / 128), (309 / 512), (141 / 512), (71 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-189 / 512), (67 / 128), (269 / 512), (77 / 128), (309 / 512), (35 / 128), (71 / 256)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLLLLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLLLLRLLTree : Tree :=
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
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 41) true)
        (Tree.split
          (Tree.witness (29 / 192) false)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-48 / 37) false))
              (Tree.witness (192 / 41) true))))
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.witness (-48 / 37) false))))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLLLLRLL : Exterior false true false (⟨(-45 / 256), (-179 / 1024), (-95 / 256), (-189 / 512), (67 / 128), (269 / 512), (309 / 512), (155 / 256), (35 / 128), (141 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-179 / 1024), (-95 / 256), (-189 / 512), (67 / 128), (269 / 512), (309 / 512), (155 / 256), (35 / 128), (141 / 512)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLLLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLLLLRLRTree : Tree :=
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
        (Tree.witness (29 / 192) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (192 / 41) true))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (29 / 192) false)
              (Tree.witness (-59 / 96) true))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-48 / 37) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (29 / 192) false)
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.witness (192 / 41) true))
            (Tree.split
              (Tree.split
                (Tree.witness (29 / 192) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.split
                (Tree.witness (29 / 192) false)
                (Tree.split
                  (Tree.witness (-59 / 96) true)
                  (Tree.witness (29 / 192) false))))))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (29 / 192) false)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (192 / 41) true))
                  (Tree.witness (15679283 / 100000000) false))))
            (Tree.witness (15679283 / 100000000) false))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLLLLRLR : Exterior false true false (⟨(-179 / 1024), (-89 / 512), (-95 / 256), (-189 / 512), (67 / 128), (269 / 512), (309 / 512), (155 / 256), (35 / 128), (141 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-179 / 1024), (-89 / 512), (-95 / 256), (-189 / 512), (67 / 128), (269 / 512), (309 / 512), (155 / 256), (35 / 128), (141 / 512)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLLLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLLLLRL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-189 / 512), (67 / 128), (269 / 512), (309 / 512), (155 / 256), (35 / 128), (141 / 512)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-189 / 512), (67 / 128), (269 / 512), (309 / 512), (155 / 256), (35 / 128), (141 / 512)⟩ : Box) 0 = (⟨(-45 / 256), (-179 / 1024), (-95 / 256), (-189 / 512), (67 / 128), (269 / 512), (309 / 512), (155 / 256), (35 / 128), (141 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-189 / 512), (67 / 128), (269 / 512), (309 / 512), (155 / 256), (35 / 128), (141 / 512)⟩ : Box) 0 = (⟨(-179 / 1024), (-89 / 512), (-95 / 256), (-189 / 512), (67 / 128), (269 / 512), (309 / 512), (155 / 256), (35 / 128), (141 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-189 / 512), (67 / 128), (269 / 512), (309 / 512), (155 / 256), (35 / 128), (141 / 512)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLLLLRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLLLLRRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLLLLRR : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-189 / 512), (67 / 128), (269 / 512), (309 / 512), (155 / 256), (141 / 512), (71 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-189 / 512), (67 / 128), (269 / 512), (309 / 512), (155 / 256), (141 / 512), (71 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLLLLR : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-189 / 512), (67 / 128), (269 / 512), (309 / 512), (155 / 256), (35 / 128), (71 / 256)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-189 / 512), (67 / 128), (269 / 512), (309 / 512), (155 / 256), (35 / 128), (71 / 256)⟩ : Box) 4 = (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-189 / 512), (67 / 128), (269 / 512), (309 / 512), (155 / 256), (35 / 128), (141 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-189 / 512), (67 / 128), (269 / 512), (309 / 512), (155 / 256), (35 / 128), (71 / 256)⟩ : Box) 4 = (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-189 / 512), (67 / 128), (269 / 512), (309 / 512), (155 / 256), (141 / 512), (71 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-189 / 512), (67 / 128), (269 / 512), (309 / 512), (155 / 256), (35 / 128), (71 / 256)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLLLL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-189 / 512), (67 / 128), (269 / 512), (77 / 128), (155 / 256), (35 / 128), (71 / 256)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-189 / 512), (67 / 128), (269 / 512), (77 / 128), (155 / 256), (35 / 128), (71 / 256)⟩ : Box) 3 = (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-189 / 512), (67 / 128), (269 / 512), (77 / 128), (309 / 512), (35 / 128), (71 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-189 / 512), (67 / 128), (269 / 512), (77 / 128), (155 / 256), (35 / 128), (71 / 256)⟩ : Box) 3 = (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-189 / 512), (67 / 128), (269 / 512), (309 / 512), (155 / 256), (35 / 128), (71 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-189 / 512), (67 / 128), (269 / 512), (77 / 128), (155 / 256), (35 / 128), (71 / 256)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLLLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-48 / 37) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-59 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 41) true)
                      (Tree.split
                        (Tree.witness (-59 / 96) true)
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.witness (-59 / 96) true)))
                (Tree.split
                  (Tree.witness (-17 / 64) true)
                  (Tree.witness (-59 / 96) true))))
            (Tree.split
              (Tree.witness (-59 / 96) true)
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-59 / 96) true)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.split
                        (Tree.witness (-59 / 96) true)
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.witness (-59 / 96) true))))))
          (Tree.witness (-48 / 37) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-59 / 96) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-48 / 37) false)
                  (Tree.witness (-59 / 96) true))
                (Tree.witness (-59 / 96) true))))
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-48 / 37) false))))
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (192 / 41) true))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (192 / 41) true)))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.witness (-59 / 96) true))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.witness (-59 / 96) true))
              (Tree.witness (-1638027 / 6250000) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLLLRL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-189 / 512), (269 / 512), (135 / 256), (77 / 128), (309 / 512), (35 / 128), (71 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-189 / 512), (269 / 512), (135 / 256), (77 / 128), (309 / 512), (35 / 128), (71 / 256)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-48 / 37) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-59 / 96) true)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (29 / 192) false))
                    (Tree.witness (-59 / 96) true)))))
            (Tree.witness (-48 / 37) false))
          (Tree.witness (-48 / 37) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-119 / 192) true)
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.witness (-59 / 96) true)))
            (Tree.split
              (Tree.witness (-59 / 96) true)
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.witness (29 / 192) false))))
          (Tree.witness (-59 / 96) true))))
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
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-59 / 96) true)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.split
                        (Tree.witness (-59 / 96) true)
                        (Tree.witness (-1638027 / 6250000) true))))))
              (Tree.witness (-1638027 / 6250000) true))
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
                        (Tree.witness (-59 / 96) true)
                        (Tree.witness (-1638027 / 6250000) true))))))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.witness (-1638027 / 6250000) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLLLRR : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-189 / 512), (269 / 512), (135 / 256), (309 / 512), (155 / 256), (35 / 128), (71 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-189 / 512), (269 / 512), (135 / 256), (309 / 512), (155 / 256), (35 / 128), (71 / 256)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLLLR : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-189 / 512), (269 / 512), (135 / 256), (77 / 128), (155 / 256), (35 / 128), (71 / 256)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-189 / 512), (269 / 512), (135 / 256), (77 / 128), (155 / 256), (35 / 128), (71 / 256)⟩ : Box) 3 = (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-189 / 512), (269 / 512), (135 / 256), (77 / 128), (309 / 512), (35 / 128), (71 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-189 / 512), (269 / 512), (135 / 256), (77 / 128), (155 / 256), (35 / 128), (71 / 256)⟩ : Box) 3 = (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-189 / 512), (269 / 512), (135 / 256), (309 / 512), (155 / 256), (35 / 128), (71 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-189 / 512), (269 / 512), (135 / 256), (77 / 128), (155 / 256), (35 / 128), (71 / 256)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLLL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-189 / 512), (67 / 128), (135 / 256), (77 / 128), (155 / 256), (35 / 128), (71 / 256)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-189 / 512), (67 / 128), (135 / 256), (77 / 128), (155 / 256), (35 / 128), (71 / 256)⟩ : Box) 2 = (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-189 / 512), (67 / 128), (269 / 512), (77 / 128), (155 / 256), (35 / 128), (71 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-189 / 512), (67 / 128), (135 / 256), (77 / 128), (155 / 256), (35 / 128), (71 / 256)⟩ : Box) 2 = (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-189 / 512), (269 / 512), (135 / 256), (77 / 128), (155 / 256), (35 / 128), (71 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-189 / 512), (67 / 128), (135 / 256), (77 / 128), (155 / 256), (35 / 128), (71 / 256)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLLRTree : Tree :=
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
                  (Tree.witness (-48 / 37) false)
                  (Tree.witness (192 / 41) true))))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (192 / 41) true))))
            (Tree.witness (192 / 41) true)))
        (Tree.witness (192 / 41) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.witness (-59 / 96) true))
          (Tree.witness (-119 / 192) true))
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.witness (-59 / 96) true)
                  (Tree.witness (192 / 41) true))))
            (Tree.witness (25000000 / 5300587) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.witness (-59 / 96) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.witness (-48 / 37) false))
            (Tree.witness (192 / 41) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (192 / 41) true)
                        (Tree.witness (-48 / 37) false))
                      (Tree.witness (192 / 41) true))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (192 / 41) true)
                        (Tree.split
                          (Tree.witness (-59 / 96) true)
                          (Tree.split
                            (Tree.witness (-119 / 192) true)
                            (Tree.witness (-17 / 64) true))))
                      (Tree.witness (192 / 41) true)))
                  (Tree.witness (-17 / 64) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-59 / 96) true)
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (-59 / 96) true))
                      (Tree.witness (192 / 41) true))))
                (Tree.split
                  (Tree.witness (-48 / 37) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (192 / 41) true))
                    (Tree.split
                      (Tree.witness (-17 / 64) true)
                      (Tree.split
                        (Tree.witness (192 / 41) true)
                        (Tree.witness (-59 / 96) true)))))))
            (Tree.witness (192 / 41) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLLR : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-189 / 512), (-47 / 128), (67 / 128), (135 / 256), (77 / 128), (155 / 256), (35 / 128), (71 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-189 / 512), (-47 / 128), (67 / 128), (135 / 256), (77 / 128), (155 / 256), (35 / 128), (71 / 256)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (77 / 128), (155 / 256), (35 / 128), (71 / 256)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (77 / 128), (155 / 256), (35 / 128), (71 / 256)⟩ : Box) 1 = (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-189 / 512), (67 / 128), (135 / 256), (77 / 128), (155 / 256), (35 / 128), (71 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (77 / 128), (155 / 256), (35 / 128), (71 / 256)⟩ : Box) 1 = (⟨(-45 / 256), (-89 / 512), (-189 / 512), (-47 / 128), (67 / 128), (135 / 256), (77 / 128), (155 / 256), (35 / 128), (71 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (77 / 128), (155 / 256), (35 / 128), (71 / 256)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLRLLTree : Tree :=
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
                (Tree.witness (-59 / 96) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-59 / 96) true)))
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-59 / 96) true))))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (-17 / 64) true)
                  (Tree.witness (15679283 / 100000000) false)))))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.witness (29 / 192) false))
            (Tree.split
              (Tree.witness (-59 / 96) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 41) true)
                      (Tree.witness (-59 / 96) true))
                    (Tree.witness (-59 / 96) true))
                  (Tree.witness (-59 / 96) true))))))
        (Tree.split
          (Tree.witness (29 / 192) false)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.witness (-17 / 64) true))))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-59 / 96) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-1638027 / 6250000) true)))))))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.witness (-17 / 64) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (15679283 / 100000000) false)))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLRLL : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-95 / 256), (-189 / 512), (67 / 128), (269 / 512), (77 / 128), (155 / 256), (35 / 128), (71 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-89 / 512), (-11 / 64), (-95 / 256), (-189 / 512), (67 / 128), (269 / 512), (77 / 128), (155 / 256), (35 / 128), (71 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-59 / 96) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-59 / 96) true))
                  (Tree.witness (-59 / 96) true))
                (Tree.witness (-59 / 96) true))))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-59 / 96) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-17 / 64) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-17 / 64) true)
                  (Tree.witness (-59 / 96) true))
                (Tree.witness (-59 / 96) true))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-59 / 96) true))
                (Tree.witness (-59 / 96) true))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-17 / 64) true))
            (Tree.split
              (Tree.witness (-59 / 96) true)
              (Tree.witness (-17 / 64) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-17 / 64) true)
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
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-119 / 192) true)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-59 / 96) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLRLRL : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-95 / 256), (-189 / 512), (269 / 512), (135 / 256), (77 / 128), (309 / 512), (35 / 128), (71 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-89 / 512), (-11 / 64), (-95 / 256), (-189 / 512), (269 / 512), (135 / 256), (77 / 128), (309 / 512), (35 / 128), (71 / 256)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (29 / 192) false)
          (Tree.witness (-59 / 96) true))
        (Tree.witness (-59 / 96) true))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-17 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 41) true)
                      (Tree.witness (-17 / 64) true))
                    (Tree.witness (-59 / 96) true)))
                (Tree.split
                  (Tree.witness (-17 / 64) true)
                  (Tree.witness (-59 / 96) true)))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-17 / 64) true)
                    (Tree.witness (-59 / 96) true)))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-59 / 96) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-59 / 96) true)
              (Tree.witness (-1638027 / 6250000) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-59 / 96) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-59 / 96) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (29 / 192) false))
          (Tree.split
            (Tree.witness (-59 / 96) true)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-17 / 64) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLRLRR : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-95 / 256), (-189 / 512), (269 / 512), (135 / 256), (309 / 512), (155 / 256), (35 / 128), (71 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-89 / 512), (-11 / 64), (-95 / 256), (-189 / 512), (269 / 512), (135 / 256), (309 / 512), (155 / 256), (35 / 128), (71 / 256)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLRLR : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-95 / 256), (-189 / 512), (269 / 512), (135 / 256), (77 / 128), (155 / 256), (35 / 128), (71 / 256)⟩ : Box) := by
  have hl : left (⟨(-89 / 512), (-11 / 64), (-95 / 256), (-189 / 512), (269 / 512), (135 / 256), (77 / 128), (155 / 256), (35 / 128), (71 / 256)⟩ : Box) 3 = (⟨(-89 / 512), (-11 / 64), (-95 / 256), (-189 / 512), (269 / 512), (135 / 256), (77 / 128), (309 / 512), (35 / 128), (71 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-89 / 512), (-11 / 64), (-95 / 256), (-189 / 512), (269 / 512), (135 / 256), (77 / 128), (155 / 256), (35 / 128), (71 / 256)⟩ : Box) 3 = (⟨(-89 / 512), (-11 / 64), (-95 / 256), (-189 / 512), (269 / 512), (135 / 256), (309 / 512), (155 / 256), (35 / 128), (71 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-89 / 512), (-11 / 64), (-95 / 256), (-189 / 512), (269 / 512), (135 / 256), (77 / 128), (155 / 256), (35 / 128), (71 / 256)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLRL : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-95 / 256), (-189 / 512), (67 / 128), (135 / 256), (77 / 128), (155 / 256), (35 / 128), (71 / 256)⟩ : Box) := by
  have hl : left (⟨(-89 / 512), (-11 / 64), (-95 / 256), (-189 / 512), (67 / 128), (135 / 256), (77 / 128), (155 / 256), (35 / 128), (71 / 256)⟩ : Box) 2 = (⟨(-89 / 512), (-11 / 64), (-95 / 256), (-189 / 512), (67 / 128), (269 / 512), (77 / 128), (155 / 256), (35 / 128), (71 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-89 / 512), (-11 / 64), (-95 / 256), (-189 / 512), (67 / 128), (135 / 256), (77 / 128), (155 / 256), (35 / 128), (71 / 256)⟩ : Box) 2 = (⟨(-89 / 512), (-11 / 64), (-95 / 256), (-189 / 512), (269 / 512), (135 / 256), (77 / 128), (155 / 256), (35 / 128), (71 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-89 / 512), (-11 / 64), (-95 / 256), (-189 / 512), (67 / 128), (135 / 256), (77 / 128), (155 / 256), (35 / 128), (71 / 256)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (192 / 41) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (29 / 192) false)
            (Tree.witness (-59 / 96) true))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.split
            (Tree.split
              (Tree.witness (29 / 192) false)
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (192 / 41) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.witness (-59 / 96) true))
            (Tree.witness (-59 / 96) true))
          (Tree.witness (-59 / 96) true)))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-59 / 96) true)
                  (Tree.witness (192 / 41) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-59 / 96) true)
                          (Tree.witness (15679283 / 100000000) false))
                        (Tree.witness (-59 / 96) true))
                      (Tree.witness (-59 / 96) true))
                    (Tree.witness (-59 / 96) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (192 / 41) true))
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (192 / 41) true)))))
              (Tree.split
                (Tree.witness (-59 / 96) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (-59 / 96) true))
                      (Tree.witness (-59 / 96) true))
                    (Tree.witness (-59 / 96) true)))))
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.witness (-119 / 192) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-59 / 96) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-59 / 96) true))
                    (Tree.witness (15679283 / 100000000) false))))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-119 / 192) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLRR : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-189 / 512), (-47 / 128), (67 / 128), (135 / 256), (77 / 128), (155 / 256), (35 / 128), (71 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-89 / 512), (-11 / 64), (-189 / 512), (-47 / 128), (67 / 128), (135 / 256), (77 / 128), (155 / 256), (35 / 128), (71 / 256)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLR : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (77 / 128), (155 / 256), (35 / 128), (71 / 256)⟩ : Box) := by
  have hl : left (⟨(-89 / 512), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (77 / 128), (155 / 256), (35 / 128), (71 / 256)⟩ : Box) 1 = (⟨(-89 / 512), (-11 / 64), (-95 / 256), (-189 / 512), (67 / 128), (135 / 256), (77 / 128), (155 / 256), (35 / 128), (71 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-89 / 512), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (77 / 128), (155 / 256), (35 / 128), (71 / 256)⟩ : Box) 1 = (⟨(-89 / 512), (-11 / 64), (-189 / 512), (-47 / 128), (67 / 128), (135 / 256), (77 / 128), (155 / 256), (35 / 128), (71 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-89 / 512), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (77 / 128), (155 / 256), (35 / 128), (71 / 256)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (77 / 128), (155 / 256), (35 / 128), (71 / 256)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (77 / 128), (155 / 256), (35 / 128), (71 / 256)⟩ : Box) 0 = (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (77 / 128), (155 / 256), (35 / 128), (71 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (77 / 128), (155 / 256), (35 / 128), (71 / 256)⟩ : Box) 0 = (⟨(-89 / 512), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (77 / 128), (155 / 256), (35 / 128), (71 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (77 / 128), (155 / 256), (35 / 128), (71 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.witness (32 / 7) true))
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.witness (-17 / 64) true)
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (192 / 41) true))
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.witness (192 / 41) true)))
            (Tree.witness (-1638027 / 6250000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (77 / 128), (155 / 256), (71 / 256), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (77 / 128), (155 / 256), (71 / 256), (9 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (77 / 128), (155 / 256), (35 / 128), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (77 / 128), (155 / 256), (35 / 128), (9 / 32)⟩ : Box) 4 = (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (77 / 128), (155 / 256), (35 / 128), (71 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (77 / 128), (155 / 256), (35 / 128), (9 / 32)⟩ : Box) 4 = (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (77 / 128), (155 / 256), (71 / 256), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (77 / 128), (155 / 256), (35 / 128), (9 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLLR)

public theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLL_checked : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (77 / 128), (155 / 256), (35 / 128), (9 / 32)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLL
private def cover7RLRLRLRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (13 / 192) false)
      (Tree.split
        (Tree.split
          (Tree.witness (5 / 96) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-64) false)
              (Tree.split
                (Tree.witness (3 / 64) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (1 / 24) false)
                    (Tree.witness (-192) false))
                  (Tree.witness (1 / 24) false))))
            (Tree.witness (3 / 64) false)))
        (Tree.witness (3 / 64) false)))
    (Tree.witness (1 / 24) false))

private theorem cover7RLRLRLRRLRR : Exterior false false false (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound false false false (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 1 cover7RLRLRLRRLRRTree (by decide +kernel)

public theorem cover7RLRLRLRRLRR_checked : Exterior false false false (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := cover7RLRLRLRRLRR

end CFM.Six.PhaseCover
