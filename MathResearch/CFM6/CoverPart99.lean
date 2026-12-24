module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover3RRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-45 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-37 / 48) true)
            (Tree.witness (29 / 32) false))
          (Tree.witness (-49 / 64) true)))
      (Tree.split
        (Tree.witness (-35 / 48) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-13 / 16) true)
            (Tree.split
              (Tree.witness (175 / 192) false)
              (Tree.witness (-57 / 64) true)))
          (Tree.witness (-55 / 64) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-19 / 24) true)
            (Tree.split
              (Tree.witness (-161 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-85 / 96) true)
                        (Tree.split
                          (Tree.split
                            (Tree.split
                              (Tree.split
                                (Tree.witness (-5 / 6) true)
                                (Tree.witness (1 / 32) false))
                              (Tree.witness (-83 / 96) true))
                            (Tree.witness (-43 / 48) true))
                          (Tree.witness (-173 / 192) true)))
                      (Tree.witness (5 / 192) false))
                    (Tree.split
                      (Tree.witness (-85 / 96) true)
                      (Tree.split
                        (Tree.witness (-173 / 192) true)
                        (Tree.split
                          (Tree.split
                            (Tree.split
                              (Tree.witness (1 / 48) false)
                              (Tree.witness (-43 / 48) true))
                            (Tree.witness (-181 / 192) true))
                          (Tree.witness (-181 / 192) true)))))
                  (Tree.witness (-179 / 192) true))
                (Tree.witness (-15 / 16) true))))
          (Tree.witness (-7 / 8) true))
        (Tree.witness (-169 / 192) true))
      (Tree.witness (-85 / 96) true)))

private theorem cover3RRLL : Exterior true false false (⟨(0), (1), (0), (1), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) :=
  check_sound true false false (⟨(0), (1), (0), (1), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 4 cover3RRLLTree (by decide +kernel)

private def cover3RRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (5 / 6) false)
              (Tree.split
                (Tree.witness (17 / 192) false)
                (Tree.witness (-23 / 32) true))))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (19 / 24) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (1 / 48) false)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (19 / 24) false)))))
        (Tree.split
          (Tree.witness (-133 / 192) true)
          (Tree.witness (-131 / 192) true)))
      (Tree.witness (5 / 6) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (85 / 96) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (13 / 192) false)
                (Tree.witness (-139 / 192) true))
              (Tree.split
                (Tree.witness (1 / 16) false)
                (Tree.witness (173 / 192) false))))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (85 / 96) false)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 96) false)
                (Tree.witness (5 / 6) false))
              (Tree.split
                (Tree.witness (-1 / 192) false)
                (Tree.split
                  (Tree.witness (1 / 192) false)
                  (Tree.witness (-137 / 192) true))))))
        (Tree.split
          (Tree.witness (-17 / 24) true)
          (Tree.witness (-133 / 192) true)))
      (Tree.split
        (Tree.witness (41 / 48) false)
        (Tree.split
          (Tree.split
            (Tree.witness (169 / 192) false)
            (Tree.witness (-77 / 96) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (51 / 64) false)))
            (Tree.witness (73 / 96) false))))))

private theorem cover3RRLRL : Exterior true false false (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true false false (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 cover3RRLRLTree (by decide +kernel)

private def cover3RRLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (5 / 96) false)
            (Tree.split
              (Tree.witness (11 / 192) false)
              (Tree.split
                (Tree.witness (-55 / 64) true)
                (Tree.witness (5 / 96) false))))
          (Tree.witness (3 / 64) false))
        (Tree.split
          (Tree.split
            (Tree.witness (1 / 192) false)
            (Tree.split
              (Tree.witness (1 / 64) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-15 / 16) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (1 / 192) false)
                      (Tree.witness (-191 / 192) true))
                    (Tree.witness (-1) true)))
                (Tree.witness (-1 / 192) false))))
          (Tree.witness (-1 / 192) false)))
      (Tree.witness (1 / 32) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-41 / 48) true)
                (Tree.witness (11 / 192) false))
              (Tree.witness (-41 / 48) true))
            (Tree.witness (-27 / 32) true))
          (Tree.witness (-163 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (5 / 192) false)
                      (Tree.witness (-181 / 192) true))
                    (Tree.witness (-181 / 192) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (5 / 192) false)
                      (Tree.witness (-179 / 192) true))
                    (Tree.witness (-15 / 16) true)))
                (Tree.witness (-1 / 192) false))
              (Tree.split
                (Tree.witness (-23 / 24) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (7 / 192) false)
                      (Tree.witness (-181 / 192) true))
                    (Tree.witness (-91 / 96) true))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1 / 192) false)
                        (Tree.witness (-181 / 192) true))
                      (Tree.witness (-181 / 192) true))
                    (Tree.witness (-91 / 96) true)))))
            (Tree.split
              (Tree.split
                (Tree.witness (-187 / 192) true)
                (Tree.split
                  (Tree.witness (7 / 192) false)
                  (Tree.witness (1 / 96) false)))
              (Tree.witness (-47 / 48) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-1 / 192) false)
              (Tree.witness (-47 / 48) true))
            (Tree.witness (-191 / 192) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (45 / 64) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1 / 192) false)
              (Tree.witness (-5 / 6) true))
            (Tree.witness (17 / 24) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (1 / 96) false)
            (Tree.witness (17 / 24) false))
          (Tree.witness (-1 / 64) false)))))

private theorem cover3RRLRRLL : Exterior true false false (⟨(0), (1 / 2), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true false false (⟨(0), (1 / 2), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 cover3RRLRRLLTree (by decide +kernel)

private def cover3RRLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (25 / 32) false)
          (Tree.split
            (Tree.witness (-163 / 192) true)
            (Tree.witness (51 / 64) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-63 / 64) true)
                (Tree.witness (1 / 192) false))
              (Tree.split
                (Tree.witness (-191 / 192) true)
                (Tree.witness (5 / 192) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (47 / 64) false))
              (Tree.witness (155 / 192) false)))
          (Tree.witness (-1) true)))
      (Tree.split
        (Tree.witness (139 / 192) false)
        (Tree.split
          (Tree.witness (145 / 192) false)
          (Tree.witness (-5 / 192) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (-41 / 48) true)
        (Tree.witness (-31 / 32) true))
      (Tree.witness (23 / 32) false)))

private theorem cover3RRLRRLR : Exterior true false false (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true false false (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 cover3RRLRRLRTree (by decide +kernel)


private theorem cover3RRLRRL : Exterior true false false (⟨(0), (1 / 2), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(0), (1 / 2), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1 / 2), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover3RRLRRLL) (hr.symm ▸ cover3RRLRRLR)

private def cover3RRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (5 / 192) false)
      (Tree.split
        (Tree.witness (-169 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 96) false)
              (Tree.witness (-41 / 48) true))
            (Tree.witness (1 / 32) false))
          (Tree.witness (-1 / 24) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (-59 / 64) true)
        (Tree.witness (1 / 64) false))
      (Tree.split
        (Tree.witness (-47 / 48) true)
        (Tree.split
          (Tree.witness (-7 / 8) true)
          (Tree.witness (-1) true)))))

private theorem cover3RRLRRR : Exterior true false false (⟨(1 / 2), (1), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true false false (⟨(1 / 2), (1), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 cover3RRLRRRTree (by decide +kernel)


private theorem cover3RRLRR : Exterior true false false (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(0), (1 / 2), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(1 / 2), (1), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover3RRLRRL) (hr.symm ▸ cover3RRLRRR)


private theorem cover3RRLR : Exterior true false false (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover3RRLRL) (hr.symm ▸ cover3RRLRR)


private theorem cover3RRL : Exterior true false false (⟨(0), (1), (0), (1), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) 3 = (⟨(0), (1), (0), (1), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) 3 = (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (-1), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1), (0), (1), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) 3 (hl.symm ▸ cover3RRLL) (hr.symm ▸ cover3RRLR)

private def cover3RRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-27 / 32) true)
    (Tree.witness (-59 / 64) true))

private theorem cover3RRRL : Exterior true false false (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (-1), (1)⟩ : Box) :=
  check_sound true false false (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (-1), (1)⟩ : Box) 4 cover3RRRLTree (by decide +kernel)

private def cover3RRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-3 / 4) true)
      (Tree.witness (-137 / 192) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-65 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 5) true)
                    (Tree.witness (-79 / 96) true))
                  (Tree.witness (-161 / 192) true))
                (Tree.witness (-48) true)))
            (Tree.split
              (Tree.witness (-145 / 192) true)
              (Tree.split
                (Tree.witness (-173 / 192) true)
                (Tree.witness (-50000000 / 18699419) false))))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-175 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-32) true)
                    (Tree.witness (-35 / 48) true))
                  (Tree.witness (-53 / 64) true))))
            (Tree.witness (-89 / 96) true)))
        (Tree.witness (-157 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 7) true)
            (Tree.witness (-48 / 17) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-64) true))
            (Tree.split
              (Tree.witness (-73 / 96) true)
              (Tree.witness (-96 / 35) false))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-73 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-133 / 192) true)
                  (Tree.witness (-27 / 32) true))
                (Tree.witness (192 / 5) true)))
            (Tree.witness (-49 / 64) true))
          (Tree.witness (-19 / 24) true)))))

private theorem cover3RRRRLLL : Exterior true false false (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true false false (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 cover3RRRRLLLTree (by decide +kernel)

private def cover3RRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-37 / 48) true)
            (Tree.witness (55 / 64) false))
          (Tree.witness (-53 / 64) true))
        (Tree.witness (-167 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-133 / 192) true)
                (Tree.witness (-11 / 16) true)))
            (Tree.witness (149 / 192) false))
          (Tree.witness (-35 / 48) true))
        (Tree.witness (-151 / 192) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-47 / 48) true)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) false)
                  (Tree.witness (-11 / 12) true)))
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (-50000000 / 18699419) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) false)
                  (Tree.witness (-181 / 192) true)))
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (-192 / 71) false))))
          (Tree.witness (-1) true))
        (Tree.witness (-187 / 192) true))
      (Tree.split
        (Tree.witness (-64 / 21) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-27 / 32) true)
              (Tree.split
                (Tree.witness (-57 / 64) true)
                (Tree.split
                  (Tree.witness (-48 / 17) false)
                  (Tree.witness (-181 / 192) true))))
            (Tree.witness (149 / 192) false))
          (Tree.witness (-15 / 16) true)))))

private theorem cover3RRRRLLR : Exterior true false false (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true false false (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 cover3RRRRLLRTree (by decide +kernel)


private theorem cover3RRRRLL : Exterior true false false (⟨(0), (1 / 2), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1 / 2), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover3RRRRLLL) (hr.symm ▸ cover3RRRRLLR)

private def cover3RRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-145 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-7 / 8) true)
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-49 / 64) true)
                      (Tree.split
                        (Tree.witness (96 / 25) false)
                        (Tree.witness (-1) true)))
                    (Tree.witness (-181 / 192) true))))
              (Tree.witness (-1) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-29 / 32) true)
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (192 / 55) false)))
              (Tree.witness (-1) true)))
          (Tree.witness (-187 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 29) false)
              (Tree.split
                (Tree.witness (-77 / 96) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) false)
                    (Tree.witness (-1) true))
                  (Tree.witness (-64 / 21) false))))
            (Tree.split
              (Tree.witness (192 / 53) false)
              (Tree.split
                (Tree.witness (-73 / 96) true)
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (64 / 19) false)))))
          (Tree.witness (-5 / 6) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (-173 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-49 / 64) true)
            (Tree.split
              (Tree.witness (-149 / 192) true)
              (Tree.split
                (Tree.witness (-71 / 96) true)
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (24 / 7) false)))))
          (Tree.witness (-169 / 192) true)))
      (Tree.split
        (Tree.witness (-1) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-167 / 192) true)
                (Tree.witness (-1) true))
              (Tree.witness (-1) true))
            (Tree.witness (-1) true))
          (Tree.witness (-1) true)))))

private theorem cover3RRRRLR : Exterior true false false (⟨(1 / 2), (1), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true false false (⟨(1 / 2), (1), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 cover3RRRRLRTree (by decide +kernel)


private theorem cover3RRRRL : Exterior true false false (⟨(0), (1), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(0), (1 / 2), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(1 / 2), (1), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover3RRRRLL) (hr.symm ▸ cover3RRRRLR)

private def cover3RRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-29 / 32) true)
          (Tree.split
            (Tree.witness (-161 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-89 / 96) true)
                      (Tree.split
                        (Tree.witness (39 / 64) false)
                        (Tree.witness (-63 / 64) true)))
                    (Tree.witness (115 / 192) false))
                  (Tree.witness (-61 / 64) true))
                (Tree.witness (-61 / 64) true))
              (Tree.witness (-23 / 24) true))))
        (Tree.witness (-57 / 64) true))
      (Tree.witness (-175 / 192) true))
    (Tree.witness (-11 / 12) true))

private theorem cover3RRRRR : Exterior true false false (⟨(0), (1), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true false false (⟨(0), (1), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 0 cover3RRRRRTree (by decide +kernel)


private theorem cover3RRRR : Exterior true false false (⟨(0), (1), (0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1), (0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover3RRRRL) (hr.symm ▸ cover3RRRRR)


private theorem cover3RRR : Exterior true false false (⟨(0), (1), (0), (1), (0), (1), (-1), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (0), (1), (-1), (1), (-1), (1)⟩ : Box) 3 = (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (-1), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (0), (1), (-1), (1), (-1), (1)⟩ : Box) 3 = (⟨(0), (1), (0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1), (0), (1), (0), (1), (-1), (1), (-1), (1)⟩ : Box) 3 (hl.symm ▸ cover3RRRL) (hr.symm ▸ cover3RRRR)


private theorem cover3RR : Exterior true false false (⟨(0), (1), (0), (1), (-1), (1), (-1), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (-1), (1), (-1), (1), (-1), (1)⟩ : Box) 2 = (⟨(0), (1), (0), (1), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (-1), (1), (-1), (1), (-1), (1)⟩ : Box) 2 = (⟨(0), (1), (0), (1), (0), (1), (-1), (1), (-1), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1), (0), (1), (-1), (1), (-1), (1), (-1), (1)⟩ : Box) 2 (hl.symm ▸ cover3RRL) (hr.symm ▸ cover3RRR)

public theorem cover3RR_checked : Exterior true false false (⟨(0), (1), (0), (1), (-1), (1), (-1), (1), (-1), (1)⟩ : Box) := cover3RR
private def cover5LLRRRRRLRLRLRLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRLRLRLRLRRLL : Exterior false true false (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 3 cover5LLRRRRRLRLRLRLRRLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLRRLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.split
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
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.split
                            (Tree.witness (-9 / 32) true)
                            (Tree.witness (15679283 / 100000000) false))))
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
                  (Tree.witness (7 / 48) false))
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
                              (Tree.witness (-59 / 192) true))
                            (Tree.witness (15679283 / 100000000) false)))
                        (Tree.split
                          (Tree.split
                            (Tree.witness (25000000 / 5300587) true)
                            (Tree.witness (15679283 / 100000000) false))
                          (Tree.witness (-60607241 / 100000000) true)))
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (-29 / 96) true))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.witness (-55 / 192) true)
                      (Tree.witness (13 / 96) false))))))
            (Tree.witness (9 / 64) false))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRLRLRLRLRRLRLLL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 1 cover5LLRRRRRLRLRLRLRRLRLLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLRRLRLLRTree : Tree :=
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
            (Tree.witness (-59 / 192) true)
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRLRLRLRLRRLRLLR : Exterior false true false (⟨(-1 / 16), (0), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 16), (0), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 1 cover5LLRRRRRLRLRLRLRRLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLRRLRLL : Exterior false true false (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 0 = (⟨(-1 / 8), (-1 / 16), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 0 = (⟨(-1 / 16), (0), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLRLRLRLRRLRLLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLRRLRLLR)

private def cover5LLRRRRRLRLRLRLRRLRLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRLRLRLRLRRLRLR : Exterior false true false (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (3 / 8), (1 / 2)⟩ : Box) 0 cover5LLRRRRRLRLRLRLRRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLRRLRL : Exterior false true false (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLRLRLRLRRLRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLRRLRLR)

private def cover5LLRRRRRLRLRLRLRRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (15679283 / 100000000) false)
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRLRLRLRLRRLRR : Exterior false true false (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 4 cover5LLRRRRRLRLRLRLRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLRRLR : Exterior false true false (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLRLRLRLRRLRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLRRLRR)


private theorem cover5LLRRRRRLRLRLRLRRL : Exterior false true false (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLRLRLRLRRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLRRLR)

private def cover5LLRRRRRLRLRLRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.witness (25 / 192) false))
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.witness (32 / 7) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (25000000 / 5300587) true)))))

private theorem cover5LLRRRRRLRLRLRLRRRL : Exterior false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (1 / 4), (3 / 8), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (1 / 4), (3 / 8), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 3 cover5LLRRRRRLRLRLRLRRRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLRRRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (32 / 7) true)))
    (Tree.split
      (Tree.split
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
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (9 / 64) false)
                      (Tree.witness (25000000 / 5300587) true))))))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.witness (-60607241 / 100000000) true))
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (-61 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-19 / 64) true)
                    (Tree.witness (1 / 8) false))
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.witness (25000000 / 5300587) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (9 / 64) false)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (15679283 / 100000000) false))))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-53 / 192) true)
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.witness (13 / 96) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (25 / 192) false))))))))

private theorem cover5LLRRRRRLRLRLRLRRRRLLLL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 2 cover5LLRRRRRLRLRLRLRRRRLLLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLRRRRLLLRTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-41 / 64) true))
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRLRLRLRLRRRRLLLR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 2 cover5LLRRRRRLRLRLRLRRRRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLRRRRLLL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 1 = (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 1 = (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLRLRLRLRRRRLLLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLRRRRLLLR)

private def cover5LLRRRRRLRLRLRLRRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (25 / 192) false)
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
                    (Tree.witness (1 / 8) false)
                    (Tree.witness (-17 / 48) true))
                  (Tree.witness (1 / 8) false)))
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (25000000 / 5300587) true)))))
            (Tree.witness (7 / 64) false)))
        (Tree.witness (15679283 / 100000000) false)))
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (192 / 41) true))
        (Tree.witness (1 / 8) false))))

private theorem cover5LLRRRRRLRLRLRLRRRRLLR : Exterior false true false (⟨(-1 / 16), (0), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 16), (0), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 1 cover5LLRRRRRLRLRLRLRRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLRRRRLL : Exterior false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 0 = (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 0 = (⟨(-1 / 16), (0), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLRLRLRLRRRRLLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLRRRRLLR)

private def cover5LLRRRRRLRLRLRLRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-61 / 192) true)
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-29 / 96) true)
        (Tree.split
          (Tree.witness (-1 / 3) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-5 / 16) true)
              (Tree.witness (11 / 96) false))
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.witness (32 / 7) true)))

private theorem cover5LLRRRRRLRLRLRLRRRRLR : Exterior false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (3 / 8), (1 / 2)⟩ : Box) 0 cover5LLRRRRRLRLRLRLRRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLRRRRL : Exterior false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLRLRLRLRRRRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLRRRRLR)

private def cover5LLRRRRRLRLRLRLRRRRRTree : Tree :=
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
                  (Tree.witness (-53 / 192) true)
                  (Tree.split
                    (Tree.witness (13 / 96) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.witness (15679283 / 100000000) false))))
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
                (Tree.witness (1 / 8) false)))
            (Tree.witness (15679283 / 100000000) false))))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.witness (1 / 8) false))
              (Tree.witness (-5 / 16) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-55 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (11 / 96) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (23 / 192) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (11 / 96) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 43) true)
                (Tree.witness (19 / 192) false))
              (Tree.witness (48 / 11) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-19 / 64) true)
                (Tree.witness (19 / 192) false))))))))

private theorem cover5LLRRRRRLRLRLRLRRRRR : Exterior false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 4 cover5LLRRRRRLRLRLRLRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLRRRR : Exterior false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLRLRLRLRRRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLRRRRR)


private theorem cover5LLRRRRRLRLRLRLRRR : Exterior false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (1 / 4), (3 / 8), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLRLRLRLRRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLRRRR)


private theorem cover5LLRRRRRLRLRLRLRR : Exterior false true false (⟨(-1 / 8), (0), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (0), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLRLRLRLRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLRRR)

public theorem cover5LLRRRRRLRLRLRLRR_checked : Exterior false true false (⟨(-1 / 8), (0), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := cover5LLRRRRRLRLRLRLRR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLLTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLL_checked : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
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
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (15679283 / 100000000) false))))
          (Tree.witness (15679283 / 100000000) false)))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) true)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (-50000000 / 18699419) true)))))
                (Tree.witness (-50000000 / 18699419) true))))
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
                        (Tree.witness (-50000000 / 18699419) true)))
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.witness (15679283 / 100000000) false))))))
      (Tree.witness (15679283 / 100000000) false)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLLTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLL_checked : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLLLLLTree : Tree :=
  (Tree.split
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
        (Tree.witness (15679283 / 100000000) false)))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLLLLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (65 / 128), (131 / 256), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (65 / 128), (131 / 256), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLLLLRLLTree : Tree :=
  (Tree.witness (-60607241 / 100000000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLLLLRLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (1 / 4), (65 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (1 / 4), (65 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLLLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLLLLRLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-39 / 64) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.witness (25000000 / 5300587) true))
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
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (5 / 32) false)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (15679283 / 100000000) false)))))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLLLLRLRLLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (131 / 256), (263 / 512), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (131 / 256), (263 / 512), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLLLLRLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLLLLRLRLLRTree : Tree :=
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
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-50000000 / 38852541) false)
                          (Tree.witness (25000000 / 5300587) true))
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.split
                            (Tree.witness (-50000000 / 38852541) false)
                            (Tree.witness (15679283 / 100000000) false))))
                      (Tree.witness (-50000000 / 38852541) false))
                    (Tree.witness (-60607241 / 100000000) true))))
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
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-50000000 / 38852541) false)))
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLLLLRLRLLR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLLLLRLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLLLLRLRLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) 2 = (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (131 / 256), (263 / 512), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) 2 = (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLLLLRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLLLLRLRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLLLLRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (25000000 / 5300587) true)))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLLLLRLRLR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLLLLRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLLLLRLRL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) 1 = (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) 1 = (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLLLLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLLLLRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLLLLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLLLLRLRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLLLLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLLLLRLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) 0 = (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) 0 = (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLLLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLLLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLLLLRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (1 / 4), (33 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (1 / 4), (33 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (1 / 4), (33 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLLLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLLLLRRTree : Tree :=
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
                (Tree.witness (-192 / 149) false)
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (15679283 / 100000000) false))))
      (Tree.witness (15679283 / 100000000) false)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLLLLRR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLLLLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) 3 = (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) 3 = (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLLLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) 2 = (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (65 / 128), (131 / 256), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) 2 = (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.witness (15679283 / 100000000) false))
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.witness (15679283 / 100000000) false)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLLLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) 1 = (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) 1 = (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (15679283 / 100000000) false)
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) 0 = (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) 0 = (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLLR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLL_checked : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLRLTree : Tree :=
  (Tree.split
    (Tree.witness (5 / 32) false)
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.witness (15679283 / 100000000) false)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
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
        (Tree.witness (15679283 / 100000000) false)))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLRRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLRRRLLTree : Tree :=
  (Tree.witness (15679283 / 100000000) false)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLRRRLL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLRRRLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-192 / 71) true)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLRRRLRLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLRRRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLRRRLRLRLTree : Tree :=
  (Tree.split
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
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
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
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLRRRLRLRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLRRRLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLRRRLRLRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-39 / 64) true)
                (Tree.witness (15679283 / 100000000) false))))))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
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
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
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
          (Tree.witness (15679283 / 100000000) false)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLRRRLRLRRLLLL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-49 / 128), (-97 / 256), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-49 / 128), (-97 / 256), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLRRRLRLRRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLRRRLRLRRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-39 / 64) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true)))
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
                    (Tree.witness (-17 / 64) true)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-17 / 64) true)))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-59 / 96) true)
                (Tree.witness (15679283 / 100000000) false))))
          (Tree.witness (15679283 / 100000000) false))))
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLRRRLRLRRLLLR : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-97 / 256), (-3 / 8), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-97 / 256), (-3 / 8), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLRRRLRLRRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLRRRLRLRRLLL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-43 / 256), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 1 = (⟨(-11 / 64), (-43 / 256), (-49 / 128), (-97 / 256), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-43 / 256), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 1 = (⟨(-11 / 64), (-43 / 256), (-97 / 256), (-3 / 8), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-43 / 256), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLRRRLRLRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLRRRLRLRRLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLRRRLRLRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.witness (-59 / 96) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLRRRLRLRRLLR : Exterior false true false (⟨(-43 / 256), (-21 / 128), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-43 / 256), (-21 / 128), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLRRRLRLRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLRRRLRLRRLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 0 = (⟨(-11 / 64), (-43 / 256), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 0 = (⟨(-43 / 256), (-21 / 128), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLRRRLRLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLRRRLRLRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLRRRLRLRRLRTree : Tree :=
  (Tree.split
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
                  (Tree.witness (-17 / 64) true)
                  (Tree.witness (-39 / 64) true)))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-59 / 96) true)))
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
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.witness (-17 / 64) true))
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-1638027 / 6250000) true)))))
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.witness (29 / 192) false))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-1638027 / 6250000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLRRRLRLRRLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLRRRLRLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLRRRLRLRRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (9 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (9 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (9 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLRRRLRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLRRRLRLRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLRRRLRLRRRTree : Tree :=
  (Tree.split
    (Tree.witness (15679283 / 100000000) false)
    (Tree.split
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
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-1638027 / 6250000) true)))))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.witness (-59 / 96) true)
                      (Tree.witness (15679283 / 100000000) false)))))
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

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLRRRLRLRRR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLRRRLRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLRRRLRLRR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 3 = (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 3 = (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLRRRLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLRRRLRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLRRRLRLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 2 = (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 2 = (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLRRRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLRRRLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLRRRLRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 1 = (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 1 = (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLRRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLRRRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLRRRLRRTree : Tree :=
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
              (Tree.witness (-13 / 48) true)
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
                  (Tree.witness (29 / 192) false))))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLRRRLRR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLRRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLRRRLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 0 = (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 0 = (⟨(-21 / 128), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLRRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLRRRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (1 / 4), (9 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (1 / 4), (9 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (1 / 4), (9 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLRRRRTree : Tree :=
  (Tree.witness (29 / 192) false)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLRRRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLRRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 2 = (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 2 = (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 1 = (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 1 = (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLRR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLR_checked : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLR
private def cover5LLRRRRRRRLRLLLRLRLRRRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (32 / 7) true)
      (Tree.split
        (Tree.witness (192 / 43) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.split
                  (Tree.witness (192 / 43) true)
                  (Tree.witness (-4 / 3) false)))
              (Tree.witness (32 / 7) true))
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 43) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 145) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-19 / 64) true)
                          (Tree.witness (-96 / 73) false))
                        (Tree.witness (192 / 43) true)))
                    (Tree.witness (-5 / 16) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-96 / 73) false)
                      (Tree.split
                        (Tree.witness (-4 / 3) false)
                        (Tree.witness (48 / 11) true)))
                    (Tree.witness (-59 / 192) true))))
              (Tree.witness (192 / 43) true)))
          (Tree.witness (-61 / 192) true))))
    (Tree.witness (25000000 / 5300587) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRRRRRLLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (3 / 8), (7 / 16)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRRRRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRRRRRLLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (32 / 7) true)
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 43) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-7 / 24) true)
            (Tree.split
              (Tree.witness (192 / 43) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 43) true)
                  (Tree.split
                    (Tree.witness (-19 / 64) true)
                    (Tree.witness (192 / 43) true)))
                (Tree.witness (-5 / 16) true))))
          (Tree.witness (32 / 7) true)))
      (Tree.witness (-61 / 192) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRRRRRLLRLL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (5 / 8), (11 / 16), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (5 / 8), (11 / 16), (3 / 8), (7 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRRRRRLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRRRRRLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.witness (192 / 43) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-31 / 96) true))))
          (Tree.witness (32 / 7) true))
        (Tree.split
          (Tree.split
            (Tree.witness (48 / 11) true)
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.witness (-21 / 64) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 43) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (48 / 11) true)
                  (Tree.split
                    (Tree.witness (-7 / 24) true)
                    (Tree.witness (192 / 43) true)))
                (Tree.witness (-5 / 16) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-119 / 192) true)
                (Tree.witness (-5 / 16) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-60607241 / 100000000) true)
                          (Tree.witness (-59 / 192) true))
                        (Tree.split
                          (Tree.witness (-41 / 64) true)
                          (Tree.witness (-59 / 192) true)))
                      (Tree.witness (-61 / 96) true))
                    (Tree.witness (-61 / 96) true))
                  (Tree.witness (-41 / 64) true))
                (Tree.witness (-59 / 192) true))))
          (Tree.witness (48 / 11) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-61 / 96) true)
                (Tree.witness (-61 / 192) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-19 / 64) true)
                      (Tree.witness (-31 / 48) true))
                    (Tree.witness (-31 / 48) true))
                  (Tree.witness (-31 / 48) true))
                (Tree.witness (-59 / 192) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-59 / 192) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-19 / 64) true))))
          (Tree.split
            (Tree.witness (192 / 43) true)
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.witness (-59 / 192) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRRRRRLLRLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (5 / 8), (11 / 16), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (5 / 8), (11 / 16), (3 / 8), (7 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRRRRRLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRRRRRLLRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (3 / 8), (7 / 16)⟩ : Box) 2 = (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (5 / 8), (11 / 16), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (3 / 8), (7 / 16)⟩ : Box) 2 = (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (5 / 8), (11 / 16), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (3 / 8), (7 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRRRRRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRRRRRLLRLR)

private def cover5LLRRRRRRRLRLLLRLRLRRRRRLLRRTree : Tree :=
  (Tree.witness (32 / 7) true)

private theorem cover5LLRRRRRRRLRLLLRLRLRRRRRLLRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (3 / 8), (7 / 16)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRRRRRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRRRRRLLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (3 / 8), (7 / 16)⟩ : Box) 1 = (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (3 / 8), (7 / 16)⟩ : Box) 1 = (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (3 / 8), (7 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRRRRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRRRRRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRRRRRLL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (3 / 8), (7 / 16)⟩ : Box) 0 = (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (3 / 8), (7 / 16)⟩ : Box) 0 = (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (3 / 8), (7 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRRRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRRRRRLLR)

private def cover5LLRRRRRRRLRLLLRLRLRRRRRLRTree : Tree :=
  (Tree.witness (-31 / 96) true)

private theorem cover5LLRRRRRRRLRLLLRLRLRRRRRLR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (7 / 16), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (7 / 16), (1 / 2)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRRRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRRRRRL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (3 / 8), (1 / 2)⟩ : Box) 4 = (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (3 / 8), (1 / 2)⟩ : Box) 4 = (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (3 / 8), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRRRRRLR)

public theorem cover5LLRRRRRRRLRLLLRLRLRRRRRL_checked : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (3 / 8), (1 / 2)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLRRRRRL
private def cover5LLRRRRRRRLRRLRRRLRLLTree : Tree :=
  (Tree.witness (-60607241 / 100000000) true)

private theorem cover5LLRRRRRRRLRRLRRRLRLL : Exterior false true false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) 0 cover5LLRRRRRRRLRRLRRRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRRLRRRLRLRLLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-11 / 16) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 23) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (64 / 15) true)
                    (Tree.split
                      (Tree.witness (-127 / 192) true)
                      (Tree.split
                        (Tree.witness (-11 / 16) true)
                        (Tree.witness (96 / 23) true))))
                  (Tree.witness (48 / 11) true))
                (Tree.witness (-2 / 3) true))
              (Tree.witness (96 / 23) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-131 / 192) true)
              (Tree.split
                (Tree.witness (96 / 23) true)
                (Tree.witness (-127 / 192) true)))
            (Tree.split
              (Tree.witness (-131 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 47) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-65 / 96) true)
                        (Tree.witness (-5 / 16) true))
                      (Tree.split
                        (Tree.witness (-65 / 96) true)
                        (Tree.witness (-5 / 16) true))))
                  (Tree.witness (96 / 23) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-125 / 192) true)
                      (Tree.split
                        (Tree.witness (-131 / 192) true)
                        (Tree.witness (-5 / 16) true)))
                    (Tree.witness (-65 / 96) true))
                  (Tree.witness (-131 / 192) true))))))
        (Tree.witness (96 / 23) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (96 / 23) true)
                (Tree.witness (-65 / 96) true)))
            (Tree.split
              (Tree.witness (-133 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (96 / 23) true)
                    (Tree.split
                      (Tree.witness (-2 / 3) true)
                      (Tree.split
                        (Tree.witness (-11 / 16) true)
                        (Tree.witness (-61 / 192) true))))
                  (Tree.witness (-127 / 192) true))
                (Tree.witness (-2 / 3) true))))
          (Tree.witness (-131 / 192) true))
        (Tree.witness (-11 / 16) true))))

private theorem cover5LLRRRRRRRLRRLRRRLRLRLLLL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (3 / 8), (1 / 2)⟩ : Box) 4 cover5LLRRRRRRRLRRLRRRLRLRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRRLRRRLRLRLLLRLTree : Tree :=
  (Tree.witness (-11 / 16) true)

private theorem cover5LLRRRRRRRLRRLRRRLRLRLLLRL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 0 cover5LLRRRRRRRLRRLRRRLRLRLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRRLRRRLRLRLLLRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 47) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (96 / 23) true)
                    (Tree.witness (-43 / 64) true))
                  (Tree.witness (-65 / 96) true))
                (Tree.witness (-65 / 96) true))
              (Tree.witness (192 / 47) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-11 / 16) true)
              (Tree.split
                (Tree.witness (192 / 47) true)
                (Tree.witness (-43 / 64) true)))
            (Tree.split
              (Tree.witness (-131 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 47) true)
                    (Tree.split
                      (Tree.witness (-127 / 192) true)
                      (Tree.split
                        (Tree.witness (-131 / 192) true)
                        (Tree.witness (-29 / 96) true))))
                  (Tree.witness (96 / 23) true))
                (Tree.witness (-2 / 3) true)))))
        (Tree.witness (96 / 23) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-133 / 192) true)
              (Tree.split
                (Tree.witness (96 / 23) true)
                (Tree.witness (-131 / 192) true)))
            (Tree.split
              (Tree.witness (-133 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-7 / 24) true)
                    (Tree.witness (-43 / 64) true))
                  (Tree.witness (-65 / 96) true))
                (Tree.witness (-65 / 96) true))))
          (Tree.witness (-131 / 192) true))
        (Tree.witness (-11 / 16) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-59 / 192) true)
          (Tree.split
            (Tree.witness (96 / 23) true)
            (Tree.witness (-7 / 24) true)))
        (Tree.witness (64 / 15) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-19 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 47) true)
                (Tree.witness (-43 / 64) true))
              (Tree.witness (-61 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-59 / 192) true)
                  (Tree.witness (96 / 23) true))
                (Tree.witness (-2 / 3) true))
              (Tree.witness (-61 / 192) true))))
        (Tree.witness (96 / 23) true))))

private theorem cover5LLRRRRRRRLRRLRRRLRLRLLLRRLLLL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (7 / 16), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (7 / 16), (1 / 2)⟩ : Box) 4 cover5LLRRRRRRRLRRLRRRLRLRLLLRRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRRLRRRLRLRLLLRRLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-65 / 96) true)
                    (Tree.witness (-55 / 192) true))
                  (Tree.witness (23 / 192) false))
                (Tree.split
                  (Tree.witness (-2 / 3) true)
                  (Tree.split
                    (Tree.witness (-11 / 16) true)
                    (Tree.split
                      (Tree.witness (-55 / 192) true)
                      (Tree.witness (-65 / 96) true)))))
              (Tree.split
                (Tree.witness (96 / 23) true)
                (Tree.witness (-131 / 192) true)))
            (Tree.witness (-43 / 64) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-19 / 64) true)
              (Tree.witness (96 / 23) true))
            (Tree.split
              (Tree.witness (-7 / 24) true)
              (Tree.witness (96 / 23) true))))
        (Tree.split
          (Tree.witness (23 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-19 / 64) true)
              (Tree.witness (192 / 47) true))
            (Tree.witness (1 / 8) false))))
      (Tree.split
        (Tree.split
          (Tree.witness (-131 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-7 / 24) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-65 / 96) true)
                    (Tree.witness (-29 / 96) true))
                  (Tree.split
                    (Tree.witness (-65 / 96) true)
                    (Tree.witness (-29 / 96) true))))
              (Tree.split
                (Tree.witness (96 / 23) true)
                (Tree.witness (-65 / 96) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-131 / 192) true)
                    (Tree.witness (-29 / 96) true))
                  (Tree.witness (-55 / 192) true))
                (Tree.witness (-65 / 96) true))
              (Tree.witness (-131 / 192) true))))
        (Tree.split
          (Tree.witness (-65 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-55 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-65 / 96) true)
                    (Tree.witness (-7 / 24) true))
                  (Tree.split
                    (Tree.witness (-65 / 96) true)
                    (Tree.witness (-19 / 64) true)))
                (Tree.split
                  (Tree.witness (-43 / 64) true)
                  (Tree.split
                    (Tree.witness (-11 / 16) true)
                    (Tree.witness (-55 / 192) true)))))
            (Tree.split
              (Tree.split
                (Tree.witness (-7 / 24) true)
                (Tree.witness (-43 / 64) true))
              (Tree.witness (-65 / 96) true))))))
    (Tree.split
      (Tree.split
        (Tree.witness (96 / 23) true)
        (Tree.split
          (Tree.witness (-131 / 192) true)
          (Tree.witness (96 / 23) true)))
      (Tree.witness (-43 / 64) true)))

private theorem cover5LLRRRRRRRLRRLRRRLRLRLLLRRLLLRLL : Exterior false true false (⟨(-1 / 8), (-7 / 64), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (27 / 32), (7 / 8), (7 / 16), (15 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-7 / 64), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (27 / 32), (7 / 8), (7 / 16), (15 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRRLRRRLRLRLLLRRLLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRRLRRRLRLRLLLRRLLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-11 / 16) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-55 / 192) true)
              (Tree.witness (-2 / 3) true))
            (Tree.witness (-43 / 64) true)))
        (Tree.witness (11 / 96) false))
      (Tree.witness (-131 / 192) true))
    (Tree.witness (-11 / 16) true))

private theorem cover5LLRRRRRRRLRRLRRRLRLRLLLRRLLLRLR : Exterior false true false (⟨(-7 / 64), (-3 / 32), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (27 / 32), (7 / 8), (7 / 16), (15 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 64), (-3 / 32), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (27 / 32), (7 / 8), (7 / 16), (15 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRRLRRRLRLRLLLRRLLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRRLRRRLRLRLLLRRLLLRL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (27 / 32), (7 / 8), (7 / 16), (15 / 32)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (27 / 32), (7 / 8), (7 / 16), (15 / 32)⟩ : Box) 0 = (⟨(-1 / 8), (-7 / 64), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (27 / 32), (7 / 8), (7 / 16), (15 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (27 / 32), (7 / 8), (7 / 16), (15 / 32)⟩ : Box) 0 = (⟨(-7 / 64), (-3 / 32), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (27 / 32), (7 / 8), (7 / 16), (15 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (27 / 32), (7 / 8), (7 / 16), (15 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRRLRRRLRLRLLLRRLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRRLRLRLLLRRLLLRLR)

private def cover5LLRRRRRRRLRRLRRRLRLRLLLRRLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-19 / 64) true)
      (Tree.witness (192 / 47) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-29 / 96) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-59 / 192) true)
                (Tree.split
                  (Tree.witness (-19 / 64) true)
                  (Tree.witness (-65 / 96) true)))
              (Tree.split
                (Tree.witness (-29 / 96) true)
                (Tree.witness (-131 / 192) true)))
            (Tree.witness (-5 / 16) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-7 / 24) true)
              (Tree.split
                (Tree.witness (-29 / 96) true)
                (Tree.witness (-65 / 96) true)))
            (Tree.witness (-5 / 16) true))))
      (Tree.split
        (Tree.witness (96 / 23) true)
        (Tree.split
          (Tree.witness (192 / 47) true)
          (Tree.split
            (Tree.witness (-65 / 96) true)
            (Tree.witness (192 / 47) true))))))

private theorem cover5LLRRRRRRRLRRLRRRLRLRLLLRRLLLRR : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (27 / 32), (7 / 8), (15 / 32), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (27 / 32), (7 / 8), (15 / 32), (1 / 2)⟩ : Box) 0 cover5LLRRRRRRRLRRLRRRLRLRLLLRRLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRRLRRRLRLRLLLRRLLLR : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (27 / 32), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (27 / 32), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (27 / 32), (7 / 8), (7 / 16), (15 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (27 / 32), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (27 / 32), (7 / 8), (15 / 32), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (27 / 32), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRRLRRRLRLRLLLRRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRRLRLRLLLRRLLLRR)


private theorem cover5LLRRRRRRRLRRLRRRLRLRLLLRRLLL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (27 / 32), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRRLRRRLRLRLLLRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRRLRLRLLLRRLLLR)

private def cover5LLRRRRRRRLRRLRRRLRLRLLLRRLLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-65 / 96) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-59 / 192) true)
                  (Tree.witness (96 / 23) true))
                (Tree.witness (-127 / 192) true))
              (Tree.witness (-61 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-59 / 192) true)
                  (Tree.witness (192 / 47) true))
                (Tree.split
                  (Tree.witness (-29 / 96) true)
                  (Tree.witness (-65 / 96) true)))
              (Tree.witness (-5 / 16) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-43 / 64) true)
              (Tree.witness (-59 / 192) true))
            (Tree.split
              (Tree.witness (-2 / 3) true)
              (Tree.witness (-59 / 192) true))))
        (Tree.split
          (Tree.witness (96 / 23) true)
          (Tree.witness (-127 / 192) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-131 / 192) true)
              (Tree.witness (-5 / 16) true))
            (Tree.split
              (Tree.witness (-65 / 96) true)
              (Tree.witness (-59 / 192) true)))
          (Tree.witness (-43 / 64) true))
        (Tree.witness (-65 / 96) true))))

private theorem cover5LLRRRRRRRLRRLRRRLRLRLLLRRLLRL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (13 / 16), (27 / 32), (7 / 16), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (13 / 16), (27 / 32), (7 / 16), (1 / 2)⟩ : Box) 4 cover5LLRRRRRRRLRRLRRRLRLRLLLRRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRRLRRRLRLRLLLRRLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-43 / 64) true)
          (Tree.split
            (Tree.witness (-67 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-2 / 3) true)
                    (Tree.split
                      (Tree.witness (-11 / 16) true)
                      (Tree.witness (-19 / 64) true)))
                  (Tree.witness (-131 / 192) true))
                (Tree.witness (-131 / 192) true))
              (Tree.witness (-11 / 16) true))))
        (Tree.witness (-133 / 192) true))
      (Tree.witness (-133 / 192) true))
    (Tree.witness (-67 / 96) true))

private theorem cover5LLRRRRRRRLRRLRRRLRLRLLLRRLLRRL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (27 / 32), (7 / 8), (7 / 16), (15 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (27 / 32), (7 / 8), (7 / 16), (15 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRRLRRRLRLRLLLRRLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRRLRRRLRLRLLLRRLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-29 / 96) true)
              (Tree.split
                (Tree.witness (-7 / 24) true)
                (Tree.split
                  (Tree.witness (-2 / 3) true)
                  (Tree.split
                    (Tree.witness (-131 / 192) true)
                    (Tree.witness (-59 / 192) true)))))
            (Tree.split
              (Tree.witness (-29 / 96) true)
              (Tree.witness (-43 / 64) true)))
          (Tree.witness (-5 / 16) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-59 / 192) true)
              (Tree.split
                (Tree.witness (-19 / 64) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-131 / 192) true)
                    (Tree.witness (-59 / 192) true))
                  (Tree.split
                    (Tree.witness (-131 / 192) true)
                    (Tree.witness (-59 / 192) true)))))
            (Tree.split
              (Tree.witness (-29 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-11 / 16) true)
                    (Tree.witness (-59 / 192) true))
                  (Tree.witness (-7 / 24) true))
                (Tree.witness (-131 / 192) true))))
          (Tree.witness (-5 / 16) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-19 / 64) true)
                (Tree.witness (-65 / 96) true))
              (Tree.witness (-131 / 192) true))
            (Tree.witness (-131 / 192) true))
          (Tree.witness (-59 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-7 / 24) true)
              (Tree.witness (-65 / 96) true))
            (Tree.witness (-65 / 96) true))
          (Tree.witness (-59 / 192) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-2 / 3) true)
          (Tree.witness (96 / 23) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 47) true)
                (Tree.witness (-131 / 192) true))
              (Tree.witness (-131 / 192) true))
            (Tree.witness (-11 / 16) true))
          (Tree.witness (4) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-133 / 192) true)
          (Tree.split
            (Tree.witness (4) true)
            (Tree.witness (-131 / 192) true)))
        (Tree.split
          (Tree.witness (-11 / 16) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-19 / 64) true)
                (Tree.witness (-2 / 3) true))
              (Tree.witness (-43 / 64) true))
            (Tree.witness (-65 / 96) true))))))

private theorem cover5LLRRRRRRRLRRLRRRLRLRLLLRRLLRRRL : Exterior false true false (⟨(-1 / 8), (-7 / 64), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (27 / 32), (7 / 8), (15 / 32), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-7 / 64), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (27 / 32), (7 / 8), (15 / 32), (1 / 2)⟩ : Box) 1 cover5LLRRRRRRRLRRLRRRLRLRLLLRRLLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRRLRRRLRLRLLLRRLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-65 / 96) true)
          (Tree.witness (-59 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-19 / 64) true)
              (Tree.witness (-11 / 16) true))
            (Tree.witness (-11 / 16) true))
          (Tree.witness (-59 / 192) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-133 / 192) true)
          (Tree.split
            (Tree.witness (-29 / 96) true)
            (Tree.witness (-131 / 192) true)))
        (Tree.split
          (Tree.witness (-133 / 192) true)
          (Tree.split
            (Tree.witness (-29 / 96) true)
            (Tree.witness (-131 / 192) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-43 / 64) true)
        (Tree.split
          (Tree.witness (-67 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-29 / 96) true)
                (Tree.witness (-131 / 192) true))
              (Tree.witness (-11 / 16) true))
            (Tree.witness (-11 / 16) true))))
      (Tree.witness (-133 / 192) true)))

private theorem cover5LLRRRRRRRLRRLRRRLRLRLLLRRLLRRRR : Exterior false true false (⟨(-7 / 64), (-3 / 32), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (27 / 32), (7 / 8), (15 / 32), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 64), (-3 / 32), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (27 / 32), (7 / 8), (15 / 32), (1 / 2)⟩ : Box) 1 cover5LLRRRRRRRLRRLRRRLRLRLLLRRLLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRRLRRRLRLRLLLRRLLRRR : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (27 / 32), (7 / 8), (15 / 32), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (27 / 32), (7 / 8), (15 / 32), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 8), (-7 / 64), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (27 / 32), (7 / 8), (15 / 32), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (27 / 32), (7 / 8), (15 / 32), (1 / 2)⟩ : Box) 0 = (⟨(-7 / 64), (-3 / 32), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (27 / 32), (7 / 8), (15 / 32), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (27 / 32), (7 / 8), (15 / 32), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRRLRRRLRLRLLLRRLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRRLRLRLLLRRLLRRRR)


private theorem cover5LLRRRRRRRLRRLRRRLRLRLLLRRLLRR : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (27 / 32), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (27 / 32), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (27 / 32), (7 / 8), (7 / 16), (15 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (27 / 32), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (27 / 32), (7 / 8), (15 / 32), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (27 / 32), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRRLRRRLRLRLLLRRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRRLRLRLLLRRLLRRR)


private theorem cover5LLRRRRRRRLRRLRRRLRLRLLLRRLLR : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (13 / 16), (27 / 32), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (27 / 32), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRRLRRRLRLRLLLRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRRLRLRLLLRRLLRR)


private theorem cover5LLRRRRRRRLRRLRRRLRLRLLLRRLL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRRLRRRLRLRLLLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRRLRLRLLLRRLLR)

private def cover5LLRRRRRRRLRRLRRRLRLRLLLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (64 / 15) true)
      (Tree.split
        (Tree.witness (-131 / 192) true)
        (Tree.witness (64 / 15) true)))
    (Tree.split
      (Tree.witness (-43 / 64) true)
      (Tree.split
        (Tree.witness (-17 / 24) true)
        (Tree.split
          (Tree.witness (192 / 47) true)
          (Tree.witness (-67 / 96) true)))))

private theorem cover5LLRRRRRRRLRRLRRRLRLRLLLRRLR : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 2 cover5LLRRRRRRRLRRLRRRLRLRLLLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRRLRRRLRLRLLLRRL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRRLRRRLRLRLLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRRLRLRLLLRRLR)

private def cover5LLRRRRRRRLRRLRRRLRLRLLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-133 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (96 / 23) true)
                      (Tree.witness (-131 / 192) true))
                    (Tree.witness (-61 / 192) true))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-59 / 192) true)
                        (Tree.witness (-65 / 96) true))
                      (Tree.witness (-65 / 96) true))
                    (Tree.witness (-61 / 192) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-11 / 16) true)
                    (Tree.witness (-5 / 16) true))
                  (Tree.split
                    (Tree.witness (-11 / 16) true)
                    (Tree.witness (-5 / 16) true))))
              (Tree.split
                (Tree.witness (96 / 23) true)
                (Tree.witness (-11 / 16) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-133 / 192) true)
                    (Tree.witness (-5 / 16) true))
                  (Tree.witness (11 / 96) false))
                (Tree.witness (-11 / 16) true))
              (Tree.witness (-133 / 192) true))))
        (Tree.split
          (Tree.witness (-11 / 16) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (11 / 96) false)
                    (Tree.witness (-5 / 16) true))
                  (Tree.witness (11 / 96) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-131 / 192) true)
                    (Tree.witness (-5 / 16) true))
                  (Tree.split
                    (Tree.witness (-131 / 192) true)
                    (Tree.witness (-59 / 192) true))))
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 47) true)
                  (Tree.split
                    (Tree.witness (-11 / 16) true)
                    (Tree.witness (192 / 47) true)))
                (Tree.witness (-65 / 96) true)))
            (Tree.witness (11 / 96) false))))
      (Tree.witness (-2 / 3) true))
    (Tree.witness (-11 / 16) true))

private theorem cover5LLRRRRRRRLRRLRRRLRLRLLLRRR : Exterior false true false (⟨(-3 / 32), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 32), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 1 cover5LLRRRRRRRLRRLRRRLRLRLLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRRLRRRLRLRLLLRR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 0 = (⟨(-3 / 32), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRRLRRRLRLRLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRRLRLRLLLRRR)


private theorem cover5LLRRRRRRRLRRLRRRLRLRLLLR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRRLRRRLRLRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRRLRLRLLLRR)


private theorem cover5LLRRRRRRRLRRLRRRLRLRLLL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRRLRRRLRLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRRLRLRLLLR)

private def cover5LLRRRRRRRLRRLRRRLRLRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (-43 / 64) true)
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-45 / 64) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-2 / 3) true)
                        (Tree.split
                          (Tree.witness (-11 / 16) true)
                          (Tree.split
                            (Tree.split
                              (Tree.witness (-5 / 16) true)
                              (Tree.witness (-65 / 96) true))
                            (Tree.witness (-65 / 96) true))))
                      (Tree.witness (-131 / 192) true))
                    (Tree.witness (-11 / 16) true))
                  (Tree.witness (-11 / 16) true)))
              (Tree.split
                (Tree.witness (-45 / 64) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-11 / 16) true)
                          (Tree.split
                            (Tree.witness (-32 / 23) false)
                            (Tree.witness (-65 / 96) true)))
                        (Tree.split
                          (Tree.witness (-11 / 16) true)
                          (Tree.split
                            (Tree.witness (-192 / 139) false)
                            (Tree.witness (-43 / 64) true))))
                      (Tree.witness (-65 / 96) true))
                    (Tree.witness (-131 / 192) true))
                  (Tree.witness (-11 / 16) true))))
            (Tree.witness (-133 / 192) true))
          (Tree.witness (-45 / 64) true))
        (Tree.witness (-45 / 64) true))))

private theorem cover5LLRRRRRRRLRRLRRRLRLRLLR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 3 cover5LLRRRRRRRLRRLRRRLRLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRRLRRRLRLRLL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRRLRRRLRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRRLRLRLLR)

private def cover5LLRRRRRRRLRRLRRRLRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-131 / 192) true)
      (Tree.split
        (Tree.witness (-35 / 48) true)
        (Tree.split
          (Tree.witness (64 / 15) true)
          (Tree.witness (-137 / 192) true))))
    (Tree.witness (-137 / 192) true))

private theorem cover5LLRRRRRRRLRRLRRRLRLRLR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 2 cover5LLRRRRRRRLRRLRRRLRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRRLRRRLRLRL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRRLRRRLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRRLRLRLR)

private def cover5LLRRRRRRRLRRLRRRLRLRRTree : Tree :=
  (Tree.witness (-133 / 192) true)

private theorem cover5LLRRRRRRRLRRLRRRLRLRR : Exterior false true false (⟨(-1 / 16), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 16), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 1 cover5LLRRRRRRRLRRLRRRLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRRLRRRLRLR : Exterior false true false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 16), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRRLRRRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRRLRLRR)


private theorem cover5LLRRRRRRRLRRLRRRLRL : Exterior false true false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 4), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 4), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 4), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRRLRRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRRLRLR)

public theorem cover5LLRRRRRRRLRRLRRRLRL_checked : Exterior false true false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 4), (1 / 2)⟩ : Box) := cover5LLRRRRRRRLRRLRRRLRL

end CFM.Six.PhaseCover
