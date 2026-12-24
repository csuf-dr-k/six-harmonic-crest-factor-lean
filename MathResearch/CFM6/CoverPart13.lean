module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover0RLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (85 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.witness (85 / 192) false)
            (Tree.split
              (Tree.witness (41 / 96) false)
              (Tree.split
                (Tree.witness (-67 / 96) true)
                (Tree.witness (77 / 192) false))))
          (Tree.witness (3 / 8) false)))
      (Tree.witness (25 / 64) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (49 / 96) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (85 / 192) false))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-55 / 96) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-137 / 192) true)
                (Tree.witness (83 / 192) false))
              (Tree.witness (-149 / 192) true))
            (Tree.witness (-49 / 64) true))
          (Tree.split
            (Tree.split
              (Tree.witness (13 / 32) false)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-11 / 16) true))))
      (Tree.split
        (Tree.witness (43 / 96) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (35 / 96) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (5 / 12) false)
                  (Tree.witness (-43 / 48) true))
                (Tree.witness (5 / 12) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (25 / 64) false)
                  (Tree.witness (-173 / 192) true))
                (Tree.witness (23 / 64) false))
              (Tree.witness (-173 / 192) true)))
          (Tree.witness (3 / 8) false)))))

private theorem cover0RLRRLL : Exterior true true true (⟨(0), (1 / 2), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true true true (⟨(0), (1 / 2), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 cover0RLRRLLTree (by decide +kernel)

private def cover0RLRRLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (85 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.witness (15 / 32) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-61 / 96) true)
                (Tree.split
                  (Tree.witness (29 / 64) false)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (7 / 16) false)))
          (Tree.witness (83 / 192) false)))
      (Tree.split
        (Tree.witness (47 / 96) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (23 / 24) true)
              (Tree.witness (23 / 48) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (89 / 192) false)
                      (Tree.witness (-23 / 32) true))
                    (Tree.witness (7 / 16) false))
                  (Tree.witness (-137 / 192) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (91 / 96) true)
                      (Tree.witness (-192 / 61) true))
                    (Tree.witness (89 / 192) false))
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (59 / 64) true))))
              (Tree.split
                (Tree.split
                  (Tree.witness (83 / 192) false)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (27 / 64) false)))
                (Tree.split
                  (Tree.witness (89 / 192) false)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (43 / 96) false))))))
          (Tree.witness (89 / 192) false))))
    (Tree.witness (29 / 64) false))

private theorem cover0RLRRLRLLL : Exterior true true true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) :=
  check_sound true true true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) 4 cover0RLRRLRLLLTree (by decide +kernel)

private def cover0RLRRLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (91 / 192) false)
            (Tree.witness (-64 / 17) true))
          (Tree.witness (19 / 48) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-65 / 96) true)
            (Tree.witness (-149 / 192) true))
          (Tree.split
            (Tree.witness (83 / 192) false)
            (Tree.witness (-55 / 64) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 29) true)
              (Tree.split
                (Tree.witness (83 / 192) false)
                (Tree.witness (-192 / 53) true)))
            (Tree.witness (-64 / 19) true))
          (Tree.split
            (Tree.witness (27 / 64) false)
            (Tree.split
              (Tree.witness (-89 / 96) true)
              (Tree.witness (19 / 48) false))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-49 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-43 / 64) true)
                    (Tree.witness (79 / 192) false))
                  (Tree.witness (-47 / 64) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-64 / 19) true)
                    (Tree.split
                      (Tree.witness (27 / 64) false)
                      (Tree.witness (-192 / 55) true)))
                  (Tree.witness (-137 / 192) true))))
            (Tree.witness (-48 / 13) true))
          (Tree.split
            (Tree.witness (181 / 192) true)
            (Tree.witness (-83 / 96) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (3 / 8) false)
        (Tree.split
          (Tree.split
            (Tree.witness (13 / 32) false)
            (Tree.split
              (Tree.witness (-45 / 64) true)
              (Tree.witness (-45 / 64) true)))
          (Tree.witness (17 / 48) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (19 / 48) false)
            (Tree.witness (64 / 5) false))
          (Tree.witness (17 / 48) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (77 / 192) false)
                  (Tree.witness (-67 / 96) true))
                (Tree.split
                  (Tree.witness (83 / 192) false)
                  (Tree.split
                    (Tree.witness (-11 / 16) true)
                    (Tree.witness (79 / 192) false))))
              (Tree.witness (25 / 64) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 7) false)
                  (Tree.witness (-47 / 64) true))
                (Tree.witness (-64 / 15) true))
              (Tree.split
                (Tree.witness (37 / 96) false)
                (Tree.witness (48 / 5) false))))
          (Tree.witness (25 / 64) false)))))

private theorem cover0RLRRLRLLR : Exterior true true true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) :=
  check_sound true true true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) 4 cover0RLRRLRLLRTree (by decide +kernel)


private theorem cover0RLRRLRLL : Exterior true true true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover0RLRRLRLLL) (hr.symm ▸ cover0RLRRLRLLR)

private def cover0RLRRLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (83 / 192) false)
    (Tree.split
      (Tree.split
        (Tree.witness (37 / 96) false)
        (Tree.witness (85 / 96) true))
      (Tree.witness (11 / 32) false)))

private theorem cover0RLRRLRLR : Exterior true true true (⟨(1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true true true (⟨(1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) 3 cover0RLRRLRLRTree (by decide +kernel)


private theorem cover0RLRRLRL : Exterior true true true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover0RLRRLRLL) (hr.symm ▸ cover0RLRRLRLR)

private def cover0RLRRLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-113 / 192) true)
          (Tree.split
            (Tree.witness (15 / 32) false)
            (Tree.split
              (Tree.witness (-53 / 64) true)
              (Tree.witness (83 / 192) false))))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-79 / 96) true)
              (Tree.witness (95 / 192) false))
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (47 / 96) false))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (31 / 32) true)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (179 / 192) true))
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (61 / 64) true))))
              (Tree.split
                (Tree.witness (-53 / 96) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-113 / 192) true)
                    (Tree.witness (91 / 192) false))
                  (Tree.witness (-7 / 12) true))))
            (Tree.witness (-127 / 192) true))
          (Tree.split
            (Tree.witness (89 / 96) true)
            (Tree.split
              (Tree.witness (-13 / 16) true)
              (Tree.witness (29 / 32) true))))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 49) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (15 / 32) false))
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (192 / 101) false)))
                (Tree.split
                  (Tree.witness (181 / 192) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (192 / 97) false)))))
            (Tree.witness (-161 / 192) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (27 / 64) false))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-37 / 64) true)
          (Tree.witness (43 / 96) false))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-55 / 96) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (11 / 24) false))
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.split
                      (Tree.witness (-9 / 64) false)
                      (Tree.witness (-60607241 / 100000000) true)))))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover0RLRRLRRLL : Exterior true true true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) :=
  check_sound true true true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) 4 cover0RLRRLRRLLTree (by decide +kernel)

private def cover0RLRRLRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-37 / 48) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-2 / 3) true)
            (Tree.witness (-37 / 48) true)))
        (Tree.witness (-25 / 32) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-67 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (37 / 96) false)
                  (Tree.witness (-51 / 64) true))
                (Tree.split
                  (Tree.witness (13 / 32) false)
                  (Tree.witness (-49 / 64) true)))
              (Tree.witness (73 / 192) false))
            (Tree.split
              (Tree.witness (-13 / 16) true)
              (Tree.split
                (Tree.witness (-3 / 4) true)
                (Tree.split
                  (Tree.witness (17 / 48) false)
                  (Tree.witness (-77 / 96) true))))))
        (Tree.witness (-37 / 48) true))))

private theorem cover0RLRRLRRLR : Exterior true true true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) :=
  check_sound true true true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) 4 cover0RLRRLRRLRTree (by decide +kernel)


private theorem cover0RLRRLRRL : Exterior true true true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover0RLRRLRRLL) (hr.symm ▸ cover0RLRRLRRLR)

private def cover0RLRRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (43 / 96) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 47) false)
                (Tree.witness (11 / 24) false))
              (Tree.witness (-41 / 48) true))
            (Tree.witness (48 / 25) false)))
        (Tree.split
          (Tree.witness (169 / 192) true)
          (Tree.witness (192 / 103) false)))
      (Tree.split
        (Tree.witness (83 / 192) false)
        (Tree.split
          (Tree.witness (5 / 12) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15 / 32) false)
                (Tree.witness (-13 / 24) true))
              (Tree.split
                (Tree.witness (83 / 96) true)
                (Tree.witness (77 / 192) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (41 / 48) true)
                (Tree.witness (5 / 12) false))
              (Tree.witness (27 / 64) false))))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-83 / 96) true)
            (Tree.split
              (Tree.witness (167 / 192) true)
              (Tree.witness (-63 / 64) true)))
          (Tree.witness (-185 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-43 / 48) true)
            (Tree.witness (41 / 48) true))
          (Tree.witness (-95 / 96) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (17 / 48) false)
          (Tree.split
            (Tree.witness (-37 / 48) true)
            (Tree.witness (19 / 48) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (73 / 192) false)
              (Tree.split
                (Tree.witness (5 / 6) true)
                (Tree.witness (1 / 3) false)))
            (Tree.witness (17 / 48) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-7 / 8) true)
                (Tree.witness (-137 / 192) true))
              (Tree.witness (-27 / 32) true))
            (Tree.split
              (Tree.witness (77 / 96) true)
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (17 / 48) false))))))))

private theorem cover0RLRRLRRR : Exterior true true true (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true true true (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) 3 cover0RLRRLRRRTree (by decide +kernel)


private theorem cover0RLRRLRR : Exterior true true true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover0RLRRLRRL) (hr.symm ▸ cover0RLRRLRRR)


private theorem cover0RLRRLR : Exterior true true true (⟨(1 / 2), (1), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(1 / 2), (1), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover0RLRRLRL) (hr.symm ▸ cover0RLRRLRR)


private theorem cover0RLRRL : Exterior true true true (⟨(0), (1), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(0), (1 / 2), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(1 / 2), (1), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(0), (1), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover0RLRRLL) (hr.symm ▸ cover0RLRRLR)

private def cover0RLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-113 / 192) true)
          (Tree.witness (5 / 16) false))
        (Tree.witness (5 / 16) false))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (-113 / 192) true)
          (Tree.witness (5 / 16) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-37 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-115 / 192) true)
                  (Tree.witness (67 / 192) false))
                (Tree.witness (-7 / 12) true)))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.split
            (Tree.witness (67 / 192) false)
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.witness (65 / 192) false))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-55 / 96) true)
              (Tree.split
                (Tree.witness (71 / 192) false)
                (Tree.witness (-7 / 12) true)))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.split
            (Tree.witness (67 / 192) false)
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover0RLRRR : Exterior true true true (⟨(0), (1), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true true true (⟨(0), (1), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 0 cover0RLRRRTree (by decide +kernel)


private theorem cover0RLRR : Exterior true true true (⟨(0), (1), (-1), (0), (0), (1), (0), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (0), (1), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (0), (1), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(0), (1), (-1), (0), (0), (1), (0), (1), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover0RLRRL) (hr.symm ▸ cover0RLRRR)

public theorem cover0RLRR_checked : Exterior true true true (⟨(0), (1), (-1), (0), (0), (1), (0), (1), (-1), (1)⟩ : Box) := cover0RLRR
private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 13) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (24 / 5) true))))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (24 / 5) true))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (15679283 / 100000000) false)))))
      (Tree.witness (24 / 5) true))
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
          (Tree.witness (25000000 / 5300587) true)))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (15 / 32), (31 / 64), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (15 / 32), (31 / 64), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 3 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLLTree (by decide +kernel)

public theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLL_checked : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (15 / 32), (31 / 64), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) := cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRLLL
private def cover5LLRRRRRLRLRLRLRLLLTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRLRLRLRLRLLL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 3 cover5LLRRRRRLRLRLRLRLLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLRLLRLLLLTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRLRLRLRLRLLRLLLL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 2 cover5LLRRRRRLRLRLRLRLLRLLLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLRLLRLLLRLTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRLRLRLRLRLLRLLLRL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (3 / 8), (7 / 16), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (3 / 8), (7 / 16), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 3 cover5LLRRRRRLRLRLRLRLLRLLLRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLRLLRLLLRRLTree : Tree :=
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
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true))))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRLRLRLRLRLLRLLLRRL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (1 / 4), (3 / 8)⟩ : Box) 4 cover5LLRRRRRLRLRLRLRLLRLLLRRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLRLLRLLLRRRLLTree : Tree :=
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
        (Tree.witness (-25 / 96) true))))

private theorem cover5LLRRRRRLRLRLRLRLLRLLLRRRLL : Exterior false true false (⟨(-1 / 4), (-7 / 32), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-7 / 32), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 1 cover5LLRRRRRLRLRLRLRLLRLLLRRRLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLRLLRLLLRRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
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
                        (Tree.split
                          (Tree.witness (25000000 / 5300587) true)
                          (Tree.split
                            (Tree.witness (25000000 / 5300587) true)
                            (Tree.witness (-1638027 / 6250000) true)))
                        (Tree.witness (25000000 / 5300587) true)))
                    (Tree.witness (25000000 / 5300587) true))))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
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
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (25000000 / 5300587) true)))
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (-49 / 192) true))))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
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
                        (Tree.split
                          (Tree.witness (25000000 / 5300587) true)
                          (Tree.split
                            (Tree.witness (25000000 / 5300587) true)
                            (Tree.split
                              (Tree.witness (15679283 / 100000000) false)
                              (Tree.witness (25000000 / 5300587) true))))))
                    (Tree.witness (-1638027 / 6250000) true))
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
                    (Tree.witness (-1638027 / 6250000) true))))))
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRLRLRLRLRLLRLLLRRRLR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 1 cover5LLRRRRRLRLRLRLRLLRLLLRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLRLLRLLLRRRL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 0 = (⟨(-1 / 4), (-7 / 32), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 0 = (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLRLRLRLRLLRLLLRRRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLRLLRLLLRRRLR)

private def cover5LLRRRRRLRLRLRLRLLRLLLRRRRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRLRLRLRLRLLRLLLRRRR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 0 cover5LLRRRRRLRLRLRLRLLRLLLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLRLLRLLLRRR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 4 = (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 4 = (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLRLRLRLRLLRLLLRRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLRLLRLLLRRRR)


private theorem cover5LLRRRRRLRLRLRLRLLRLLLRR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 3 = (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 3 = (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLRLRLRLRLLRLLLRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLRLLRLLLRRR)


private theorem cover5LLRRRRRLRLRLRLRLLRLLLR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 2 = (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (3 / 8), (7 / 16), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 2 = (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLRLRLRLRLLRLLLRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLRLLRLLLRR)


private theorem cover5LLRRRRRLRLRLRLRLLRLLL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 1 = (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 1 = (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLRLRLRLRLLRLLLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLRLLRLLLR)

private def cover5LLRRRRRLRLRLRLRLLRLLRLTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRLRLRLRLRLLRLLRL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 2 cover5LLRRRRRLRLRLRLRLLRLLRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLRLLRLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRLRLRLRLRLLRLLRRL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (3 / 8), (7 / 16), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (3 / 8), (7 / 16), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 3 cover5LLRRRRRLRLRLRLRLLRLLRRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLRLLRLLRRRLLLLTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRLRLRLRLRLLRLLRRRLLLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 2 cover5LLRRRRRLRLRLRLRLLRLLRRRLLLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLRLLRLLRRRLLLRLTree : Tree :=
  (Tree.witness (25000000 / 5300587) true)

private theorem cover5LLRRRRRLRLRLRLRLLRLLRRRLLLRL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (7 / 16), (15 / 32), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (7 / 16), (15 / 32), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 3 cover5LLRRRRRLRLRLRLRLLRLLRRRLLLRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLRLLRLLRRRLLLRRLTree : Tree :=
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
                (Tree.witness (-53 / 192) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.witness (25000000 / 5300587) true)))
    (Tree.witness (25000000 / 5300587) true))

private theorem cover5LLRRRRRLRLRLRLRLLRLLRRRLLLRRL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (1 / 4), (5 / 16)⟩ : Box) 4 cover5LLRRRRRLRLRLRLRLLRLLRRRLLLRRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLRLLRLLRRRLLLRRRTree : Tree :=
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
                (Tree.witness (-17 / 64) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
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
                          (Tree.split
                            (Tree.witness (-1638027 / 6250000) true)
                            (Tree.witness (25000000 / 5300587) true))
                          (Tree.split
                            (Tree.witness (-1638027 / 6250000) true)
                            (Tree.witness (25000000 / 5300587) true)))
                        (Tree.witness (25000000 / 5300587) true))))))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.split
                            (Tree.witness (-1638027 / 6250000) true)
                            (Tree.witness (25000000 / 5300587) true)))
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.witness (15679283 / 100000000) false))
                        (Tree.witness (-1638027 / 6250000) true)))))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (5 / 32) false)))))
              (Tree.witness (-1638027 / 6250000) true))))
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
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (25000000 / 5300587) true))))
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true))))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRLRLRLRLRLLRLLRRRLLLRRR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 4 cover5LLRRRRRLRLRLRLRLLRLLRRRLLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLRLLRLLRRRLLLRR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 3 = (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 3 = (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLRLRLRLRLLRLLRRRLLLRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLRLLRLLRRRLLLRRR)


private theorem cover5LLRRRRRLRLRLRLRLLRLLRRRLLLR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 2 = (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (7 / 16), (15 / 32), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 2 = (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLRLRLRLRLLRLLRRRLLLRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLRLLRLLRRRLLLRR)


private theorem cover5LLRRRRRLRLRLRLRLLRLLRRRLLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 1 = (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 1 = (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLRLRLRLRLLRLLRRRLLLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLRLLRLLRRRLLLR)

private def cover5LLRRRRRLRLRLRLRLLRLLRRRLLRLTree : Tree :=
  (Tree.witness (-13 / 48) true)

private theorem cover5LLRRRRRLRLRLRLRLLRLLRRRLLRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-13 / 32), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-13 / 32), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 2 cover5LLRRRRRLRLRLRLRLLRLLRRRLLRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLRLLRLLRRRLLRRLTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRLRLRLRLRLLRLLRRRLLRRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (7 / 16), (15 / 32), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (7 / 16), (15 / 32), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 3 cover5LLRRRRRLRLRLRLRLLRLLRRRLLRRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLRLLRLLRRRLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-53 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (-7 / 24) true)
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
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (25000000 / 5300587) true)))))
                (Tree.split
                  (Tree.witness (-9 / 32) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-60607241 / 100000000) true))))
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-55 / 192) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) true))))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRLRLRLRLRLLRLLRRRLLRRRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (1 / 4), (5 / 16)⟩ : Box) 4 cover5LLRRRRRLRLRLRLRLLRLLRRRLLRRRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLRLLRLLRRRLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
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
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-1638027 / 6250000) true)))))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (15679283 / 100000000) false)))))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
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
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true)))))))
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
                  (Tree.witness (-9 / 32) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false)))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRLRLRLRLRLLRLLRRRLLRRRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 4 cover5LLRRRRRLRLRLRLRLLRLLRRRLLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLRLLRLLRRRLLRRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 3 = (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 3 = (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLRLRLRLRLLRLLRRRLLRRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLRLLRLLRRRLLRRRR)


private theorem cover5LLRRRRRLRLRLRLRLLRLLRRRLLRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 2 = (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (7 / 16), (15 / 32), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 2 = (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLRLRLRLRLLRLLRRRLLRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLRLLRLLRRRLLRRR)


private theorem cover5LLRRRRRLRLRLRLRLLRLLRRRLLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 1 = (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-13 / 32), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 1 = (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLRLRLRLRLLRLLRRRLLRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLRLLRLLRRRLLRR)


private theorem cover5LLRRRRRLRLRLRLRLLRLLRRRLL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 0 = (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 0 = (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLRLRLRLRLLRLLRRRLLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLRLLRLLRRRLLR)

private def cover5LLRRRRRLRLRLRLRLLRLLRRRLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRLRLRLRLRLLRLLRRRLR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (5 / 16), (3 / 8)⟩ : Box) 0 cover5LLRRRRRLRLRLRLRLLRLLRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLRLLRLLRRRL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (1 / 4), (3 / 8)⟩ : Box) 4 = (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (1 / 4), (3 / 8)⟩ : Box) 4 = (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (1 / 4), (3 / 8)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLRLRLRLRLLRLLRRRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLRLLRLLRRRLR)

private def cover5LLRRRRRLRLRLRLRLLRLLRRRRLLLTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRLRLRLRLRLLRLLRRRRLLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 2 cover5LLRRRRRLRLRLRLRLLRLLRRRRLLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLRLLRLLRRRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (25000000 / 5300587) true))
    (Tree.witness (-49 / 192) true))

private theorem cover5LLRRRRRLRLRLRLRLLRLLRRRRLLRL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (7 / 16), (15 / 32), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (7 / 16), (15 / 32), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 3 cover5LLRRRRRLRLRLRLRLLRLLRRRRLLRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLRLLRLLRRRRLLRRLLLTree : Tree :=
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
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (25000000 / 5300587) true))))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.witness (15679283 / 100000000) false))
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
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRLRLRLRLRLLRLLRRRRLLRRLLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 1 cover5LLRRRRRLRLRLRLRLLRLLRRRRLLRRLLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLRLLRLLRRRRLLRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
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
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.split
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
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRLRLRLRLRLLRLLRRRRLLRRLLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 1 cover5LLRRRRRLRLRLRLRLLRLLRRRRLLRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLRLLRLLRRRRLLRRLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 0 = (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 0 = (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLRLRLRLRLLRLLRRRRLLRRLLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLRLLRLLRRRRLLRRLLR)

private def cover5LLRRRRRLRLRLRLRLLRLLRRRRLLRRLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRLRLRLRLRLLRLLRRRRLLRRLR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) 0 cover5LLRRRRRLRLRLRLRLLRLLRRRRLLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLRLLRLLRRRRLLRRL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (1 / 4), (5 / 16)⟩ : Box) 4 = (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (1 / 4), (5 / 16)⟩ : Box) 4 = (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (1 / 4), (5 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLRLRLRLRLLRLLRRRRLLRRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLRLLRLLRRRRLLRRLR)

private def cover5LLRRRRRLRLRLRLRLLRLLRRRRLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true)))))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRLRLRLRLRLLRLLRRRRLLRRR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (19 / 32), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (19 / 32), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 4 cover5LLRRRRRLRLRLRLRLLRLLRRRRLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLRLLRLLRRRRLLRR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 3 = (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 3 = (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (19 / 32), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLRLRLRLRLLRLLRRRRLLRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLRLLRLLRRRRLLRRR)


private theorem cover5LLRRRRRLRLRLRLRLLRLLRRRRLLR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 2 = (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (7 / 16), (15 / 32), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 2 = (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLRLRLRLRLLRLLRRRRLLRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLRLLRLLRRRRLLRR)


private theorem cover5LLRRRRRLRLRLRLRLLRLLRRRRLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 1 = (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 1 = (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLRLRLRLRLLRLLRRRRLLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLRLLRLLRRRRLLR)

private def cover5LLRRRRRLRLRLRLRLLRLLRRRRLRTree : Tree :=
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
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.witness (15679283 / 100000000) false)))
                  (Tree.witness (15679283 / 100000000) false))))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRLRLRLRLRLLRLLRRRRLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 1 cover5LLRRRRRLRLRLRLRLLRLLRRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLRLLRLLRRRRL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 0 = (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 0 = (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLRLRLRLRLLRLLRRRRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLRLLRLLRRRRLR)

private def cover5LLRRRRRLRLRLRLRLLRLLRRRRRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRLRLRLRLRLLRLLRRRRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 0 cover5LLRRRRRLRLRLRLRLLRLLRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLRLLRLLRRRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 4 = (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 4 = (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLRLRLRLRLLRLLRRRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLRLLRLLRRRRR)


private theorem cover5LLRRRRRLRLRLRLRLLRLLRRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 3 = (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 3 = (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLRLRLRLRLLRLLRRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLRLLRLLRRRR)


private theorem cover5LLRRRRRLRLRLRLRLLRLLRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 2 = (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (3 / 8), (7 / 16), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 2 = (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLRLRLRLRLLRLLRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLRLLRLLRRR)


private theorem cover5LLRRRRRLRLRLRLRLLRLLR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 1 = (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 1 = (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLRLRLRLRLLRLLRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLRLLRLLRR)


private theorem cover5LLRRRRRLRLRLRLRLLRLL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 0 = (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 0 = (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLRLRLRLRLLRLLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLRLLRLLR)

private def cover5LLRRRRRLRLRLRLRLLRLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRLRLRLRLRLLRLR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (3 / 8), (1 / 2)⟩ : Box) 0 cover5LLRRRRRLRLRLRLRLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLRLLRL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLRLRLRLRLLRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLRLLRLR)

private def cover5LLRRRRRLRLRLRLRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1 / 4) true)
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
              (Tree.witness (-1638027 / 6250000) true))))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRLRLRLRLRLLRR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 4 cover5LLRRRRRLRLRLRLRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLRLLR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLRLRLRLRLLRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLRLLRR)


private theorem cover5LLRRRRRLRLRLRLRLL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLRLRLRLRLLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLRLLR)

private def cover5LLRRRRRLRLRLRLRLRLTree : Tree :=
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
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRLRLRLRLRLRL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (1 / 4), (3 / 8), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (1 / 4), (3 / 8), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 3 cover5LLRRRRRLRLRLRLRLRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLRLRRLLLTree : Tree :=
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
                                (Tree.witness (25000000 / 5300587) true)
                                (Tree.witness (15679283 / 100000000) false))
                              (Tree.witness (25000000 / 5300587) true))))
                        (Tree.witness (25000000 / 5300587) true)))
                    (Tree.witness (25000000 / 5300587) true))))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true))))
    (Tree.witness (25000000 / 5300587) true))

private theorem cover5LLRRRRRLRLRLRLRLRRLLL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 1 cover5LLRRRRRLRLRLRLRLRRLLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLRLRRLLRLLTree : Tree :=
  (Tree.witness (25000000 / 5300587) true)

private theorem cover5LLRRRRRLRLRLRLRLRRLLRLL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (3 / 8), (7 / 16), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (3 / 8), (7 / 16), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 3 cover5LLRRRRRLRLRLRLRLRRLLRLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLRLRRLLRLRLTree : Tree :=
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
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (15679283 / 100000000) false)))
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.witness (25000000 / 5300587) true)))
    (Tree.witness (25000000 / 5300587) true))

private theorem cover5LLRRRRRLRLRLRLRLRRLLRLRL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (1 / 4), (3 / 8)⟩ : Box) 4 cover5LLRRRRRLRLRLRLRLRRLLRLRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLRLRRLLRLRRLTree : Tree :=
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
                        (Tree.witness (15679283 / 100000000) false)))))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (15679283 / 100000000) false)))))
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
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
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
                    (Tree.witness (7 / 48) false)))
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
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
              (Tree.witness (15679283 / 100000000) false)))))
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (25000000 / 5300587) true))))))

private theorem cover5LLRRRRRLRLRLRLRLRRLLRLRRL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 0 cover5LLRRRRRLRLRLRLRLRRLLRLRRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLRLRRLLRLRRRTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRLRLRLRLRLRRLLRLRRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 0 cover5LLRRRRRLRLRLRLRLRRLLRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLRLRRLLRLRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 4 = (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 4 = (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLRLRLRLRLRRLLRLRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLRLRRLLRLRRR)


private theorem cover5LLRRRRRLRLRLRLRLRRLLRLR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 3 = (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 3 = (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLRLRLRLRLRRLLRLRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLRLRRLLRLRR)


private theorem cover5LLRRRRRLRLRLRLRLRRLLRL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 2 = (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (3 / 8), (7 / 16), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 2 = (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLRLRLRLRLRRLLRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLRLRRLLRLR)

private def cover5LLRRRRRLRLRLRLRLRRLLRRTree : Tree :=
  (Tree.witness (25000000 / 5300587) true)

private theorem cover5LLRRRRRLRLRLRLRLRRLLRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 2 cover5LLRRRRRLRLRLRLRLRRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLRLRRLLR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 1 = (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 1 = (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLRLRLRLRLRRLLRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLRLRRLLRR)


private theorem cover5LLRRRRRLRLRLRLRLRRLL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 0 = (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 0 = (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLRLRLRLRLRRLLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLRLRRLLR)

private def cover5LLRRRRRLRLRLRLRLRRLRTree : Tree :=
  (Tree.witness (25000000 / 5300587) true)

private theorem cover5LLRRRRRLRLRLRLRLRRLR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (3 / 8), (1 / 2)⟩ : Box) 0 cover5LLRRRRRLRLRLRLRLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLRLRRL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLRLRLRLRLRRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLRLRRLR)

private def cover5LLRRRRRLRLRLRLRLRRRLLLLTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRLRLRLRLRLRRRLLLL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (3 / 8), (7 / 16), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (3 / 8), (7 / 16), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 3 cover5LLRRRRRLRLRLRLRLRRRLLLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLRLRRRLLLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.witness (-1 / 4) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (25000000 / 5300587) true))))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-49 / 192) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-50000000 / 38852541) false)))
            (Tree.split
              (Tree.witness (-1 / 4) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (-49 / 192) true))))))
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.witness (25000000 / 5300587) true))

private theorem cover5LLRRRRRLRLRLRLRLRRRLLLRLLL : Exterior false true false (⟨(-1 / 4), (-7 / 32), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-7 / 32), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) 1 cover5LLRRRRRLRLRLRLRLRRRLLLRLLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLRLRRRLLLRLLRTree : Tree :=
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
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-1 / 4) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (25000000 / 5300587) true)
                          (Tree.witness (-50000000 / 38852541) false))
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
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-49 / 192) true)
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (-50000000 / 38852541) false)))
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-49 / 192) true))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (25000000 / 5300587) true))))))
          (Tree.witness (-25 / 96) true))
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
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (15679283 / 100000000) false))))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (25000000 / 5300587) true)))))

private theorem cover5LLRRRRRLRLRLRLRLRRRLLLRLLR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) 1 cover5LLRRRRRLRLRLRLRLRRRLLLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLRLRRRLLLRLL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) 0 = (⟨(-1 / 4), (-7 / 32), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) 0 = (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLRLRLRLRLRRRLLLRLLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLRLRRRLLLRLLR)

private def cover5LLRRRRRLRLRLRLRLRRRLLLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRLRLRLRLRLRRRLLLRLR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 0 cover5LLRRRRRLRLRLRLRLRRRLLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLRLRRRLLLRL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (5 / 8), (11 / 16), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (5 / 8), (11 / 16), (1 / 4), (3 / 8)⟩ : Box) 4 = (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (5 / 8), (11 / 16), (1 / 4), (3 / 8)⟩ : Box) 4 = (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (5 / 8), (11 / 16), (1 / 4), (3 / 8)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLRLRLRLRLRRRLLLRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLRLRRRLLLRLR)

private def cover5LLRRRRRLRLRLRLRLRRRLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-49 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-25 / 96) true)
                  (Tree.split
                    (Tree.witness (-1 / 4) true)
                    (Tree.witness (-50000000 / 38852541) false)))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-25 / 96) true))
                      (Tree.witness (15679283 / 100000000) false)))))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-1 / 4) true)))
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
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (15679283 / 100000000) false)))
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-48 / 37) false)))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-47 / 192) true)))))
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
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.witness (15679283 / 100000000) false)))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRLRLRLRLRLRRRLLLRR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (11 / 16), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (11 / 16), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 4 cover5LLRRRRRLRLRLRLRLRRRLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLRLRRRLLLR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 3 = (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (5 / 8), (11 / 16), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 3 = (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (11 / 16), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLRLRLRLRLRRRLLLRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLRLRRRLLLRR)


private theorem cover5LLRRRRRLRLRLRLRLRRRLLL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 2 = (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (3 / 8), (7 / 16), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 2 = (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLRLRLRLRLRRRLLLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLRLRRRLLLR)

private def cover5LLRRRRRLRLRLRLRLRRRLLRTree : Tree :=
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
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRLRLRLRLRLRRRLLR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-5 / 16), (-1 / 4), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-5 / 16), (-1 / 4), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 2 cover5LLRRRRRLRLRLRLRLRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLRLRRRLL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 1 = (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 1 = (⟨(-1 / 4), (-3 / 16), (-5 / 16), (-1 / 4), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLRLRLRLRLRRRLLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLRLRRRLLR)

private def cover5LLRRRRRLRLRLRLRLRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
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
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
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
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.split
                            (Tree.witness (25000000 / 5300587) true)
                            (Tree.witness (15679283 / 100000000) false))))))
                  (Tree.witness (15679283 / 100000000) false)))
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
                    (Tree.witness (32 / 7) true)))))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (192 / 43) true))))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (9 / 64) false)))))
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.witness (32 / 7) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (32 / 7) true)))))

private theorem cover5LLRRRRRLRLRLRLRLRRRLR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 1 cover5LLRRRRRLRLRLRLRLRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLRLRRRL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 0 = (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 0 = (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLRLRLRLRLRRRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLRLRRRLR)

private def cover5LLRRRRRLRLRLRLRLRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (32 / 19) false)
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRLRLRLRLRLRRRR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 0 cover5LLRRRRRLRLRLRLRLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLRLRRR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLRLRLRLRLRRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLRLRRRR)


private theorem cover5LLRRRRRLRLRLRLRLRR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLRLRLRLRLRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLRLRRR)


private theorem cover5LLRRRRRLRLRLRLRLR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (1 / 4), (3 / 8), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLRLRLRLRLRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLRLRR)


private theorem cover5LLRRRRRLRLRLRLRL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLRLRLRLRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLRLR)

public theorem cover5LLRRRRRLRLRLRLRL_checked : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := cover5LLRRRRRLRLRLRLRL
private def cover5LLRRRRRRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 39) false)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-31 / 96) true)
              (Tree.split
                (Tree.witness (-67 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 19) false)
                    (Tree.witness (-5 / 16) true))
                  (Tree.witness (-3 / 8) true))))))
        (Tree.witness (-71 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (96 / 59) false))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 65) true)
                    (Tree.witness (-29 / 96) true))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-9 / 32) true)))))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 67) true)
          (Tree.split
            (Tree.witness (-64 / 23) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 67) true)
                    (Tree.witness (-25 / 64) true))
                  (Tree.witness (-7 / 16) true))
                (Tree.split
                  (Tree.witness (-192 / 143) false)
                  (Tree.witness (-73 / 192) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-11 / 24) true))
                (Tree.witness (-192 / 143) false)))))
        (Tree.witness (-25 / 64) true))
      (Tree.split
        (Tree.witness (-3) true)
        (Tree.split
          (Tree.witness (-3) true)
          (Tree.witness (-3 / 8) true)))))

private theorem cover5LLRRRRRRRRLL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 2 cover5LLRRRRRRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (8 / 5) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 115) false)
          (Tree.split
            (Tree.split
              (Tree.witness (8 / 5) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 47) false)
                  (Tree.witness (-13 / 32) true))
                (Tree.split
                  (Tree.witness (-64 / 49) false)
                  (Tree.witness (192 / 119) false))))
            (Tree.witness (48 / 11) true)))
        (Tree.witness (192 / 115) false))
      (Tree.split
        (Tree.split
          (Tree.witness (32 / 21) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-48 / 35) false)
                  (Tree.witness (64 / 39) false))
                (Tree.split
                  (Tree.witness (-64 / 47) false)
                  (Tree.witness (8 / 5) false)))
              (Tree.witness (-64 / 47) false))
            (Tree.split
              (Tree.witness (192 / 121) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 71) false)
                  (Tree.witness (192 / 47) true))
                (Tree.witness (-24 / 17) false)))))
        (Tree.witness (192 / 121) false))))

private theorem cover5LLRRRRRRRRLR : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 2 cover5LLRRRRRRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRRL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 1 = (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 1 = (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRRLL) (hr.symm ▸ cover5LLRRRRRRRRLR)

public theorem cover5LLRRRRRRRRL_checked : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := cover5LLRRRRRRRRL
private def cover5RRRLRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (5 / 64) false)
        (Tree.split
          (Tree.split
            (Tree.witness (17 / 192) false)
            (Tree.split
              (Tree.witness (192 / 23) true)
              (Tree.split
                (Tree.witness (8) true)
                (Tree.witness (5 / 96) false))))
          (Tree.split
            (Tree.witness (7 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (3 / 64) false)
                  (Tree.witness (96 / 13) true))
                (Tree.witness (1 / 24) false))
              (Tree.witness (1 / 48) false)))))
      (Tree.witness (7 / 96) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-61 / 192) true)
                (Tree.witness (1 / 64) false))
              (Tree.witness (-35 / 96) true)))
          (Tree.witness (-35 / 96) true)))
      (Tree.witness (-1 / 96) false)))

private theorem cover5RRRLRLLLL : Exterior false true false (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 cover5RRRLRLLLLTree (by decide +kernel)

private def cover5RRRLRLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 11) true)
            (Tree.split
              (Tree.witness (8) true)
              (Tree.witness (13 / 192) false)))
          (Tree.witness (192 / 25) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 7) true)
              (Tree.witness (5 / 96) false))
            (Tree.witness (1 / 32) false))
          (Tree.split
            (Tree.witness (48 / 7) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (3 / 64) false)
                (Tree.witness (25000000 / 5300587) true))))))
      (Tree.split
        (Tree.witness (8) true)
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 9) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (1 / 64) false)
                (Tree.witness (192 / 31) true))))
          (Tree.witness (64 / 9) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (5 / 64) false)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 25) true)
              (Tree.witness (-96 / 17) false))
            (Tree.split
              (Tree.witness (32 / 5) true)
              (Tree.split
                (Tree.witness (5 / 96) false)
                (Tree.witness (192 / 31) true)))))
        (Tree.split
          (Tree.witness (5 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (13 / 192) false)
                (Tree.witness (-64 / 11) false))
              (Tree.witness (13 / 192) false))
            (Tree.witness (7 / 192) false))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-32 / 7) false)
            (Tree.split
              (Tree.witness (192 / 29) true)
              (Tree.split
                (Tree.witness (5 / 192) false)
                (Tree.witness (-192 / 37) false))))
          (Tree.witness (-96 / 17) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 11) false)
            (Tree.witness (1 / 96) false))
          (Tree.split
            (Tree.witness (-192 / 37) false)
            (Tree.split
              (Tree.witness (192 / 31) true)
              (Tree.witness (-32 / 5) false)))))))

private theorem cover5RRRLRLLLRL : Exterior false true false (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 0 cover5RRRLRLLLRLTree (by decide +kernel)

private def cover5RRRLRLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-35 / 96) true)
              (Tree.witness (1 / 48) false))
            (Tree.witness (-79 / 192) true))
          (Tree.witness (192 / 103) false))
        (Tree.split
          (Tree.witness (-7 / 16) true)
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (-23 / 48) true)
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (-91 / 192) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (-35 / 96) true)
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-1 / 192) false))
            (Tree.witness (-27 / 64) true))
          (Tree.witness (25000000 / 5300587) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1 / 192) false)
          (Tree.witness (32 / 17) false))
        (Tree.witness (-1 / 192) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 96) false)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (1 / 192) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-1 / 64) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1 / 64) false)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (-5 / 192) false)))
              (Tree.witness (-1 / 48) false)))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (64 / 35) false)
                (Tree.witness (25000000 / 5300587) true)))))
        (Tree.split
          (Tree.witness (-5 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (1 / 96) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-1 / 48) false)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (-1 / 32) false)))))))

private theorem cover5RRRLRLLLRR : Exterior false true false (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 0 cover5RRRLRLLLRRTree (by decide +kernel)


private theorem cover5RRRLRLLLR : Exterior false true false (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover5RRRLRLLLRL) (hr.symm ▸ cover5RRRLRLLLRR)


private theorem cover5RRRLRLLL : Exterior false true false (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover5RRRLRLLLL) (hr.symm ▸ cover5RRRLRLLLR)

private def cover5RRRLRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (1 / 192) false)
        (Tree.split
          (Tree.witness (1 / 24) false)
          (Tree.split
            (Tree.witness (1 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (17 / 24) false)
                (Tree.witness (-1 / 192) false))
              (Tree.witness (-1 / 48) false)))))
      (Tree.witness (-1 / 192) false))
    (Tree.witness (-1 / 32) false))

private theorem cover5RRRLRLLRL : Exterior false true false (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 cover5RRRLRLLRLTree (by decide +kernel)

private def cover5RRRLRLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-29 / 64) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 25) true)
                  (Tree.witness (-23 / 48) true))
                (Tree.witness (192 / 29) true))
              (Tree.split
                (Tree.witness (1 / 24) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (1 / 32) false)
                    (Tree.witness (-16 / 3) false))
                  (Tree.split
                    (Tree.witness (1 / 48) false)
                    (Tree.witness (-192 / 31) false)))))
            (Tree.split
              (Tree.split
                (Tree.witness (-85 / 192) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (-1 / 192) false)
                    (Tree.witness (25000000 / 5300587) true))))
              (Tree.witness (0) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 25) true)
              (Tree.split
                (Tree.witness (-53 / 96) true)
                (Tree.witness (-96 / 17) false)))
            (Tree.witness (192 / 35) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-25 / 48) true)
                (Tree.witness (35 / 48) false))
              (Tree.split
                (Tree.witness (-13 / 24) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (1 / 64) false)
                    (Tree.witness (-53 / 96) true))
                  (Tree.witness (-95 / 192) true))))
            (Tree.witness (1 / 64) false))
          (Tree.witness (-33 / 64) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1 / 192) false)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (-1 / 192) false)))
        (Tree.witness (-91 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.witness (7 / 192) false)
          (Tree.split
            (Tree.witness (-192 / 31) false)
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 96) false)
                (Tree.witness (-96 / 13) false))
              (Tree.witness (1 / 192) false))))
        (Tree.split
          (Tree.witness (1 / 96) false)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-7 / 12) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-5 / 192) false)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-37 / 64) true)))
              (Tree.witness (-5 / 192) false)))))))

private theorem cover5RRRLRLLRRL : Exterior false true false (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 0 cover5RRRLRLLRRLTree (by decide +kernel)

private def cover5RRRLRLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-31 / 64) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-41 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (-47 / 96) true)
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (-23 / 48) true)))
        (Tree.witness (-89 / 192) true)))
    (Tree.witness (-1 / 48) false))

private theorem cover5RRRLRLLRRR : Exterior false true false (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 0 cover5RRRLRLLRRRTree (by decide +kernel)


private theorem cover5RRRLRLLRR : Exterior false true false (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover5RRRLRLLRRL) (hr.symm ▸ cover5RRRLRLLRRR)


private theorem cover5RRRLRLLR : Exterior false true false (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover5RRRLRLLRL) (hr.symm ▸ cover5RRRLRLLRR)


private theorem cover5RRRLRLL : Exterior false true false (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover5RRRLRLLL) (hr.symm ▸ cover5RRRLRLLR)

private def cover5RRRLRLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 13) true)
              (Tree.split
                (Tree.witness (1 / 12) false)
                (Tree.witness (-64 / 15) false)))
            (Tree.split
              (Tree.witness (6) true)
              (Tree.witness (1 / 16) false)))
          (Tree.witness (192 / 31) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (47 / 64) false)
              (Tree.witness (5 / 96) false))
            (Tree.witness (7 / 192) false))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 29) true)
              (Tree.witness (-192 / 35) false))
            (Tree.split
              (Tree.witness (192 / 35) true)
              (Tree.witness (7 / 192) false)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 11) false)
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 17) true)
                (Tree.witness (2 / 3) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-64 / 15) false)
                      (Tree.witness (11 / 192) false))
                    (Tree.witness (-192 / 41) false))
                  (Tree.witness (3 / 64) false))
                (Tree.split
                  (Tree.witness (-96 / 19) false)
                  (Tree.split
                    (Tree.witness (11 / 192) false)
                    (Tree.witness (-64 / 13) false))))))
          (Tree.split
            (Tree.witness (-4) false)
            (Tree.witness (96 / 17) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (137 / 192) false)
            (Tree.split
              (Tree.witness (43 / 64) false)
              (Tree.witness (1 / 24) false)))
          (Tree.split
            (Tree.witness (-24 / 5) false)
            (Tree.split
              (Tree.witness (2 / 3) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 35) false)
                  (Tree.witness (7 / 192) false))
                (Tree.witness (65 / 96) false)))))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (5 / 64) false)
          (Tree.split
            (Tree.witness (-96 / 23) false)
            (Tree.split
              (Tree.split
                (Tree.witness (3 / 64) false)
                (Tree.witness (-24 / 5) false))
              (Tree.witness (3 / 64) false))))
        (Tree.split
          (Tree.witness (1 / 32) false)
          (Tree.split
            (Tree.witness (-64 / 13) false)
            (Tree.witness (1 / 96) false))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 47) false)
            (Tree.split
              (Tree.split
                (Tree.witness (5 / 96) false)
                (Tree.witness (-96 / 19) false))
              (Tree.witness (3 / 64) false)))
          (Tree.witness (-192 / 43) false))
        (Tree.split
          (Tree.witness (1 / 16) false)
          (Tree.witness (-96 / 17) false)))))

private theorem cover5RRRLRLRLLL : Exterior false true false (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 0 cover5RRRLRLRLLLTree (by decide +kernel)

private def cover5RRRLRLRLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (1 / 32) false))
        (Tree.witness (-1 / 3) true))
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (1 / 192) false))
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (-21 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-31 / 96) true)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (-17 / 48) true))))))
    (Tree.split
      (Tree.witness (-1 / 3) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-65 / 192) true)
          (Tree.witness (-1 / 192) false))
        (Tree.witness (-73 / 192) true))))

private theorem cover5RRRLRLRLLRLL : Exterior false true false (⟨(0), (1 / 4), (1 / 2), (3 / 4), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 4), (1 / 2), (3 / 4), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 2 cover5RRRLRLRLLRLLTree (by decide +kernel)

private def cover5RRRLRLRLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-24 / 23) true)
              (Tree.witness (1 / 48) false))
            (Tree.split
              (Tree.witness (-64 / 63) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (1 / 48) false))
                  (Tree.witness (-61 / 192) true))))))
        (Tree.witness (-5 / 16) true))
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-5 / 16) true))
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (1 / 64) false)
                      (Tree.witness (-192 / 173) true))))
                (Tree.witness (25000000 / 5300587) true)))))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 47) true)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (-21 / 64) true))
            (Tree.split
              (Tree.witness (-192 / 179) true)
              (Tree.split
                (Tree.witness (-1 / 3) true)
                (Tree.witness (192 / 41) true)))))))
    (Tree.split
      (Tree.witness (-59 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-11 / 32) true))
            (Tree.witness (121 / 192) false))
          (Tree.split
            (Tree.witness (1 / 48) false)
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 48) false)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (1 / 96) false))))
        (Tree.witness (-17 / 48) true))))

private theorem cover5RRRLRLRLLRLR : Exterior false true false (⟨(0), (1 / 4), (3 / 4), (1), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 4), (3 / 4), (1), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 2 cover5RRRLRLRLLRLRTree (by decide +kernel)


private theorem cover5RRRLRLRLLRL : Exterior false true false (⟨(0), (1 / 4), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 1 = (⟨(0), (1 / 4), (1 / 2), (3 / 4), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 1 = (⟨(0), (1 / 4), (3 / 4), (1), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 4), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 1 (hl.symm ▸ cover5RRRLRLRLLRLL) (hr.symm ▸ cover5RRRLRLRLLRLR)

private def cover5RRRLRLRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (1 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (1 / 64) false)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (0) false)))
            (Tree.witness (1 / 192) false))
          (Tree.witness (1 / 96) false)))
      (Tree.witness (-1 / 48) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-64 / 61) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 191) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (1 / 64) false))
              (Tree.split
                (Tree.witness (-96 / 19) false)
                (Tree.split
                  (Tree.witness (1 / 48) false)
                  (Tree.witness (-64 / 13) false))))
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (-1 / 192) false))
              (Tree.witness (-16 / 3) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 191) true)
                (Tree.witness (-1 / 192) false))
              (Tree.witness (-96 / 89) true))
            (Tree.witness (-64 / 63) true))))
      (Tree.witness (1 / 192) false)))

private theorem cover5RRRLRLRLLRR : Exterior false true false (⟨(1 / 4), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound false true false (⟨(1 / 4), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 1 cover5RRRLRLRLLRRTree (by decide +kernel)


private theorem cover5RRRLRLRLLR : Exterior false true false (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 0 = (⟨(0), (1 / 4), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 0 (hl.symm ▸ cover5RRRLRLRLLRL) (hr.symm ▸ cover5RRRLRLRLLRR)


private theorem cover5RRRLRLRLL : Exterior false true false (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover5RRRLRLRLLL) (hr.symm ▸ cover5RRRLRLRLLR)

private def cover5RRRLRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (6) true)
        (Tree.witness (-96 / 17) false))
      (Tree.witness (-96 / 17) false))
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
                  (Tree.witness (-73 / 192) true)
                  (Tree.witness (32 / 7) true))))
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.witness (192 / 43) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (0) false)
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.witness (-1 / 192) false))
                  (Tree.witness (-192 / 37) false)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-1 / 192) false))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1 / 48) false)
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.witness (-7 / 192) false))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (0) false)
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.witness (-1 / 64) false)))))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.witness (1 / 48) false)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-1 / 24) false))
                  (Tree.witness (-192 / 29) false))))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-24 / 5) false)
              (Tree.split
                (Tree.witness (192 / 43) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 179) true)
                    (Tree.witness (-192 / 31) false))
                  (Tree.witness (-16 / 3) false))))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-6) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1 / 48) false)
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.witness (-1 / 32) false))
                  (Tree.split
                    (Tree.witness (-64 / 9) false)
                    (Tree.witness (-1 / 192) false)))
                (Tree.witness (-1 / 192) false)))
            (Tree.witness (-192 / 31) false))))))

private theorem cover5RRRLRLRLR : Exterior false true false (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) 4 cover5RRRLRLRLRTree (by decide +kernel)


private theorem cover5RRRLRLRL : Exterior false true false (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover5RRRLRLRLL) (hr.symm ▸ cover5RRRLRLRLR)

private def cover5RRRLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (11 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (45 / 64) false)
                (Tree.split
                  (Tree.witness (1 / 32) false)
                  (Tree.witness (17 / 24) false)))
              (Tree.witness (7 / 192) false)))
          (Tree.witness (11 / 16) false))
        (Tree.witness (11 / 16) false))
      (Tree.split
        (Tree.witness (5 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.witness (1 / 32) false)
            (Tree.split
              (Tree.witness (-96 / 19) false)
              (Tree.witness (1 / 192) false)))
          (Tree.witness (67 / 96) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (-1 / 64) false)
        (Tree.split
          (Tree.split
            (Tree.witness (0) false)
            (Tree.split
              (Tree.witness (21 / 32) false)
              (Tree.witness (-37 / 96) true)))
          (Tree.witness (0) false)))
      (Tree.witness (-1 / 32) false)))

private theorem cover5RRRLRLRRL : Exterior false true false (⟨(0), (1 / 2), (1 / 2), (1), (1 / 2), (1), (-1), (-1 / 2), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 2), (1 / 2), (1), (1 / 2), (1), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 cover5RRRLRLRRLTree (by decide +kernel)

private def cover5RRRLRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 29) true)
                (Tree.witness (23 / 32) false))
              (Tree.witness (-96 / 17) false))
            (Tree.split
              (Tree.witness (96 / 17) true)
              (Tree.split
                (Tree.witness (1 / 32) false)
                (Tree.split
                  (Tree.witness (-32 / 5) false)
                  (Tree.split
                    (Tree.witness (0) false)
                    (Tree.witness (-192 / 31) false))))))
          (Tree.witness (64 / 11) true))
        (Tree.split
          (Tree.split
            (Tree.witness (47 / 64) false)
            (Tree.split
              (Tree.witness (21 / 32) false)
              (Tree.split
                (Tree.witness (-1 / 192) false)
                (Tree.witness (127 / 192) false))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 5) true)
                (Tree.witness (-6) false))
              (Tree.witness (-64 / 11) false))
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 35) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-35 / 64) true)
                      (Tree.witness (-95 / 192) true))
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (-64 / 9) false))))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 37) false)
            (Tree.split
              (Tree.witness (125 / 192) false)
              (Tree.witness (-32 / 5) false)))
          (Tree.witness (-6) false))
        (Tree.split
          (Tree.witness (43 / 64) false)
          (Tree.witness (-192 / 25) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 37) false)
            (Tree.witness (1 / 64) false))
          (Tree.witness (-6) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 11) false)
                  (Tree.split
                    (Tree.witness (0) false)
                    (Tree.witness (-64 / 11) false)))
                (Tree.witness (-96 / 17) false))
              (Tree.witness (-192 / 31) false))
            (Tree.witness (-1 / 64) false))
          (Tree.witness (-192 / 25) false)))
      (Tree.witness (-8) false)))

private theorem cover5RRRLRLRRRL : Exterior false true false (⟨(0), (1 / 2), (1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 2), (1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 0 cover5RRRLRLRRRLTree (by decide +kernel)

private def cover5RRRLRLRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-19 / 48) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (-1 / 96) false))
          (Tree.witness (-27 / 64) true))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (31 / 48) false)
            (Tree.witness (-7 / 192) false))
          (Tree.witness (-85 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-1 / 2) true))
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-1 / 64) false)
                  (Tree.witness (25000000 / 5300587) true)))))
          (Tree.split
            (Tree.witness (-11 / 24) true)
            (Tree.split
              (Tree.witness (-95 / 192) true)
              (Tree.split
                (Tree.witness (192 / 43) true)
                (Tree.witness (-31 / 64) true)))))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (5 / 8) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1 / 96) false)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (1 / 192) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (5 / 8) false)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (59 / 96) false))))
          (Tree.split
            (Tree.witness (-25 / 64) true)
            (Tree.split
              (Tree.witness (-37 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-37 / 96) true)
                  (Tree.witness (192 / 41) true))
                (Tree.witness (-1 / 48) false)))))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.witness (59 / 96) false)
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (192 / 43) true)
              (Tree.witness (-192 / 25) false)))
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 43) true)
                (Tree.split
                  (Tree.witness (-83 / 192) true)
                  (Tree.witness (192 / 41) true)))
              (Tree.witness (4) true)))))))

private theorem cover5RRRLRLRRRRL : Exterior false true false (⟨(0), (1 / 4), (1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 4), (1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 1 cover5RRRLRLRRRRLTree (by decide +kernel)

private def cover5RRRLRLRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-7 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-1 / 64) false))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (-192 / 25) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-1 / 24) false)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-1 / 24) false)))
            (Tree.witness (-3 / 64) false))))
      (Tree.split
        (Tree.witness (-11 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-7 / 192) false)
              (Tree.split
                (Tree.witness (-8) false)
                (Tree.witness (-1 / 96) false)))
            (Tree.witness (-1 / 24) false))
          (Tree.witness (-11 / 192) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (1 / 192) false)
        (Tree.witness (-8) false))
      (Tree.split
        (Tree.witness (-1 / 32) false)
        (Tree.split
          (Tree.witness (-96 / 13) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-7 / 192) false)
              (Tree.witness (-48 / 5) false))
            (Tree.witness (-5 / 96) false))))))

private theorem cover5RRRLRLRRRRR : Exterior false true false (⟨(1 / 4), (1 / 2), (1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) :=
  check_sound false true false (⟨(1 / 4), (1 / 2), (1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 1 cover5RRRLRLRRRRRTree (by decide +kernel)


private theorem cover5RRRLRLRRRR : Exterior false true false (⟨(0), (1 / 2), (1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 0 = (⟨(0), (1 / 4), (1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 2), (1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 0 (hl.symm ▸ cover5RRRLRLRRRRL) (hr.symm ▸ cover5RRRLRLRRRRR)


private theorem cover5RRRLRLRRR : Exterior false true false (⟨(0), (1 / 2), (1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 2), (1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover5RRRLRLRRRL) (hr.symm ▸ cover5RRRLRLRRRR)


private theorem cover5RRRLRLRR : Exterior false true false (⟨(0), (1 / 2), (1 / 2), (1), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (1 / 2), (1), (1 / 2), (1), (-1), (-1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 2), (1 / 2), (1), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover5RRRLRLRRL) (hr.symm ▸ cover5RRRLRLRRR)


private theorem cover5RRRLRLR : Exterior false true false (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (1 / 2), (1), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover5RRRLRLRL) (hr.symm ▸ cover5RRRLRLRR)


private theorem cover5RRRLRL : Exterior false true false (⟨(0), (1 / 2), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 2), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover5RRRLRLL) (hr.symm ▸ cover5RRRLRLR)

private def cover5RRRLRRLLTree : Tree :=
  (Tree.split
    (Tree.witness (1 / 32) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 24) false)
              (Tree.split
                (Tree.witness (-6) false)
                (Tree.witness (96 / 47) false)))
            (Tree.witness (3 / 64) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 13) false)
                (Tree.witness (1 / 32) false))
              (Tree.witness (-96 / 17) false))
            (Tree.split
              (Tree.witness (5 / 192) false)
              (Tree.witness (-192 / 29) false))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (5 / 192) false)
              (Tree.witness (192 / 91) false))
            (Tree.witness (1 / 32) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 35) false)
                (Tree.witness (1 / 96) false))
              (Tree.split
                (Tree.witness (-192 / 37) false)
                (Tree.split
                  (Tree.witness (-6) false)
                  (Tree.witness (96 / 47) false))))
            (Tree.split
              (Tree.witness (1 / 96) false)
              (Tree.witness (-96 / 13) false)))))
      (Tree.split
        (Tree.split
          (Tree.witness (1 / 64) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1 / 64) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (48 / 25) false)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (192 / 103) false))
                (Tree.witness (16 / 9) false)))
            (Tree.witness (-1 / 48) false)))
        (Tree.split
          (Tree.witness (-1 / 96) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1 / 32) false)
              (Tree.witness (192 / 101) false))
            (Tree.witness (-1 / 24) false))))))

private theorem cover5RRRLRRLL : Exterior false true false (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 cover5RRRLRRLLTree (by decide +kernel)

private def cover5RRRLRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-1 / 32) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (1 / 96) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1 / 96) false)
              (Tree.split
                (Tree.witness (-6) false)
                (Tree.witness (-1 / 64) false)))
            (Tree.split
              (Tree.witness (-7 / 192) false)
              (Tree.split
                (Tree.witness (-67 / 96) true)
                (Tree.witness (-1 / 24) false)))))
        (Tree.split
          (Tree.witness (-1 / 96) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1 / 32) false)
              (Tree.split
                (Tree.witness (-192 / 29) false)
                (Tree.witness (-1 / 24) false)))
            (Tree.split
              (Tree.witness (-11 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-32 / 5) false))
                  (Tree.witness (0) false))
                (Tree.witness (-13 / 192) false))))))
      (Tree.witness (-11 / 192) false)))

private theorem cover5RRRLRRLR : Exterior false true false (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) 3 cover5RRRLRRLRTree (by decide +kernel)


private theorem cover5RRRLRRL : Exterior false true false (⟨(1 / 2), (1), (0), (1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(1 / 2), (1), (0), (1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover5RRRLRRLL) (hr.symm ▸ cover5RRRLRRLR)

private def cover5RRRLRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (1 / 24) false)
            (Tree.split
              (Tree.witness (-48 / 11) false)
              (Tree.witness (5 / 192) false)))
          (Tree.witness (1 / 48) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 11) false)
              (Tree.witness (1 / 32) false))
            (Tree.witness (-24 / 5) false))
          (Tree.split
            (Tree.witness (5 / 192) false)
            (Tree.witness (-96 / 17) false))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (1 / 32) false)
            (Tree.split
              (Tree.witness (-24 / 5) false)
              (Tree.witness (1 / 192) false)))
          (Tree.witness (1 / 192) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-24 / 5) false)
              (Tree.witness (-50000000 / 38852541) true))
            (Tree.witness (-16 / 3) false))
          (Tree.split
            (Tree.witness (1 / 64) false)
            (Tree.witness (-192 / 29) false)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-1 / 96) false)
        (Tree.split
          (Tree.witness (-24 / 23) true)
          (Tree.witness (-1 / 32) false)))
      (Tree.witness (0) false)))

private theorem cover5RRRLRRRLL : Exterior false true false (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 cover5RRRLRRRLLTree (by decide +kernel)

private def cover5RRRLRRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-192 / 29) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (1 / 96) false)
                  (Tree.witness (-16 / 3) false))
                (Tree.split
                  (Tree.witness (-1 / 192) false)
                  (Tree.witness (-96 / 17) false)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-5 / 192) false)
                  (Tree.split
                    (Tree.witness (-96 / 95) true)
                    (Tree.witness (-7 / 192) false)))
                (Tree.witness (-1 / 48) false)))
            (Tree.split
              (Tree.witness (-192 / 35) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-192 / 29) false))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 103) false)
                    (Tree.split
                      (Tree.witness (-3 / 64) false)
                      (Tree.witness (25000000 / 5300587) true)))
                  (Tree.witness (-64 / 11) false)))))
          (Tree.split
            (Tree.witness (-1 / 32) false)
            (Tree.witness (-192 / 23) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 37) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (-1 / 64) false))
                  (Tree.witness (-12 / 11) true))
                (Tree.witness (-24 / 23) true)))
            (Tree.witness (-192 / 35) false))
          (Tree.split
            (Tree.witness (1 / 192) false)
            (Tree.witness (-6) false))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1 / 64) false)
                  (Tree.witness (-6) false))
                (Tree.witness (1 / 192) false))
              (Tree.witness (-1 / 32) false))
            (Tree.split
              (Tree.witness (-6) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 53) false)
                  (Tree.witness (-192 / 31) false))
                (Tree.witness (16 / 9) false))))
          (Tree.split
            (Tree.witness (-5 / 96) false)
            (Tree.split
              (Tree.witness (-48 / 7) false)
              (Tree.witness (-3 / 64) false))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 17) false)
              (Tree.witness (-50000000 / 38852541) true))
            (Tree.witness (-64 / 11) false))
          (Tree.split
            (Tree.witness (-5 / 192) false)
            (Tree.witness (-192 / 29) false))))))

private theorem cover5RRRLRRRLR : Exterior false true false (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) 4 cover5RRRLRRRLRTree (by decide +kernel)


private theorem cover5RRRLRRRL : Exterior false true false (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover5RRRLRRRLL) (hr.symm ▸ cover5RRRLRRRLR)

private def cover5RRRLRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (1 / 48) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 25) false)
            (Tree.split
              (Tree.witness (1 / 64) false)
              (Tree.witness (-48 / 7) false)))
          (Tree.witness (-48 / 7) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 96) false)
              (Tree.witness (-32 / 5) false))
            (Tree.split
              (Tree.witness (-5 / 192) false)
              (Tree.witness (-192 / 25) false)))
          (Tree.witness (-192 / 25) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (-1 / 32) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-3 / 64) false)
              (Tree.witness (-64 / 9) false))
            (Tree.witness (-5 / 192) false)))
        (Tree.witness (-1 / 64) false))))

private theorem cover5RRRLRRRR : Exterior false true false (⟨(1 / 2), (1), (1 / 2), (1), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(1 / 2), (1), (1 / 2), (1), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) 3 cover5RRRLRRRRTree (by decide +kernel)


private theorem cover5RRRLRRR : Exterior false true false (⟨(1 / 2), (1), (1 / 2), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (1 / 2), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (1 / 2), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(1 / 2), (1), (1 / 2), (1), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(1 / 2), (1), (1 / 2), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover5RRRLRRRL) (hr.symm ▸ cover5RRRLRRRR)


private theorem cover5RRRLRR : Exterior false true false (⟨(1 / 2), (1), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(1 / 2), (1), (0), (1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(1 / 2), (1), (1 / 2), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(1 / 2), (1), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover5RRRLRRL) (hr.symm ▸ cover5RRRLRRR)


private theorem cover5RRRLR : Exterior false true false (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(0), (1 / 2), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(1 / 2), (1), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover5RRRLRL) (hr.symm ▸ cover5RRRLRR)

public theorem cover5RRRLR_checked : Exterior false true false (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := cover5RRRLR

end CFM.Six.PhaseCover
