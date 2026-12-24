module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover0RLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-41 / 96) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-85 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1 / 32) false)
              (Tree.witness (-83 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-47 / 96) true)
                    (Tree.witness (17 / 32) false))
                  (Tree.witness (-91 / 192) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-11 / 24) true)
                    (Tree.split
                      (Tree.witness (-3 / 64) false)
                      (Tree.witness (13 / 24) false)))
                  (Tree.split
                    (Tree.witness (-47 / 96) true)
                    (Tree.split
                      (Tree.witness (-1 / 12) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-31 / 64) true)
                          (Tree.split
                            (Tree.split
                              (Tree.witness (-1 / 2) true)
                              (Tree.witness (17 / 32) false))
                            (Tree.witness (-31 / 64) true)))
                        (Tree.witness (-97 / 192) true))))))
              (Tree.witness (-31 / 64) true))))
        (Tree.split
          (Tree.witness (-15 / 32) true)
          (Tree.split
            (Tree.witness (-7 / 96) false)
            (Tree.split
              (Tree.witness (-1 / 16) false)
              (Tree.witness (-103 / 192) true))))))
    (Tree.witness (-49 / 96) true))

private theorem cover0RLLL : Exterior true true true (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) :=
  check_sound true true true (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 4 cover0RLLLTree (by decide +kernel)

private def cover0RLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-97 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-79 / 192) true)
                (Tree.split
                  (Tree.witness (-95 / 192) true)
                  (Tree.witness (-64 / 21) true)))
              (Tree.witness (-11 / 24) true))
            (Tree.split
              (Tree.witness (192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-23 / 48) true)
                  (Tree.witness (192) false))
                (Tree.split
                  (Tree.witness (-35 / 64) true)
                  (Tree.witness (64) false)))))
          (Tree.witness (-47 / 96) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (89 / 192) false)
              (Tree.witness (-19 / 32) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-37 / 64) true)
                (Tree.witness (29 / 64) false))
              (Tree.witness (-115 / 192) true)))
          (Tree.witness (-7 / 12) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 29) true)
                (Tree.split
                  (Tree.witness (41 / 96) false)
                  (Tree.witness (-64 / 19) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-19 / 32) true)
                  (Tree.witness (-96 / 29) true))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-32 / 9) true))))
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 59) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-121 / 192) true)
                    (Tree.witness (83 / 192) false))
                  (Tree.witness (-96 / 29) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-96 / 29) true))
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (77 / 192) false)
              (Tree.witness (-113 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-113 / 192) true)
                  (Tree.witness (16) false))
                (Tree.witness (19 / 48) false))
              (Tree.witness (-60607241 / 100000000) true))))))
    (Tree.split
      (Tree.split
        (Tree.witness (-7 / 12) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-33 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-85 / 192) true)
                (Tree.witness (-115 / 192) true))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-55 / 96) true)))
      (Tree.witness (-115 / 192) true)))

private theorem cover0RLLRLL : Exterior true true true (⟨(0), (1 / 2), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true true true (⟨(0), (1 / 2), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 cover0RLLRLLTree (by decide +kernel)

private def cover0RLLRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-49 / 96) true)
              (Tree.witness (-48) false))
            (Tree.split
              (Tree.witness (-103 / 192) true)
              (Tree.witness (192) false)))
          (Tree.witness (-1 / 2) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-89 / 192) true)
              (Tree.witness (-32) false))
            (Tree.split
              (Tree.witness (-23 / 48) true)
              (Tree.witness (-192 / 67) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-49 / 96) true)
              (Tree.witness (-192) false))
            (Tree.split
              (Tree.witness (-103 / 192) true)
              (Tree.witness (48) false)))))
      (Tree.witness (-97 / 192) true))
    (Tree.split
      (Tree.witness (192) false)
      (Tree.split
        (Tree.split
          (Tree.witness (32) false)
          (Tree.witness (-47 / 96) true))
        (Tree.witness (96 / 5) false))))

private theorem cover0RLLRLRLL : Exterior true true true (⟨(1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true true true (⟨(1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 cover0RLLRLRLLTree (by decide +kernel)

private def cover0RLLRLRLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-53 / 96) true)
        (Tree.split
          (Tree.witness (-64 / 21) true)
          (Tree.witness (-53 / 96) true)))
      (Tree.split
        (Tree.witness (31 / 64) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (29 / 64) false)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-32 / 11) true)
                (Tree.witness (85 / 192) false))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.witness (83 / 192) false)
            (Tree.split
              (Tree.witness (7 / 16) false)
              (Tree.witness (-60607241 / 100000000) true))))))
    (Tree.witness (-7 / 12) true))

private theorem cover0RLLRLRLRLLL : Exterior true true true (⟨(1 / 2), (3 / 4), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true true true (⟨(1 / 2), (3 / 4), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 1 cover0RLLRLRLRLLLTree (by decide +kernel)

private def cover0RLLRLRLRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-17 / 32) true)
              (Tree.split
                (Tree.witness (-17 / 32) true)
                (Tree.witness (-64 / 23) true)))
            (Tree.witness (-53 / 96) true))
          (Tree.split
            (Tree.witness (-192 / 65) true)
            (Tree.split
              (Tree.witness (-103 / 192) true)
              (Tree.split
                (Tree.witness (-17 / 32) true)
                (Tree.witness (-96 / 35) true)))))
        (Tree.witness (-17 / 32) true))
      (Tree.witness (-16 / 5) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (31 / 64) false)
            (Tree.split
              (Tree.witness (-13 / 24) true)
              (Tree.witness (91 / 192) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 2) false)
                (Tree.witness (-48 / 17) true))
              (Tree.witness (91 / 192) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (1 / 2) false)
                      (Tree.witness (-13 / 24) true))
                    (Tree.split
                      (Tree.witness (25 / 48) false)
                      (Tree.split
                        (Tree.witness (-13 / 24) true)
                        (Tree.witness (49 / 96) false))))
                  (Tree.witness (-25 / 48) true))
                (Tree.witness (-192 / 65) true))
              (Tree.witness (95 / 192) false))))
        (Tree.split
          (Tree.witness (91 / 192) false)
          (Tree.split
            (Tree.witness (91 / 192) false)
            (Tree.split
              (Tree.witness (-13 / 24) true)
              (Tree.witness (89 / 192) false)))))
      (Tree.split
        (Tree.witness (-192 / 61) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (48) false)
              (Tree.witness (41 / 96) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-115 / 192) true)
                (Tree.witness (-64 / 21) true))
              (Tree.witness (43 / 96) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 21) true)
              (Tree.witness (43 / 96) false))
            (Tree.split
              (Tree.witness (-192 / 61) true)
              (Tree.split
                (Tree.witness (11 / 24) false)
                (Tree.witness (-192 / 61) true))))))))

private theorem cover0RLLRLRLRLLRL : Exterior true true true (⟨(3 / 4), (1), (-1), (-3 / 4), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true true true (⟨(3 / 4), (1), (-1), (-3 / 4), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 2 cover0RLLRLRLRLLRLTree (by decide +kernel)

private def cover0RLLRLRLRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-107 / 192) true)
      (Tree.split
        (Tree.witness (-64 / 21) true)
        (Tree.witness (-109 / 192) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-13 / 24) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-35 / 64) true)
              (Tree.split
                (Tree.witness (47 / 48) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (1 / 2) false)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.split
                      (Tree.witness (63 / 64) true)
                      (Tree.witness (-37 / 64) true)))
                  (Tree.split
                    (Tree.witness (-109 / 192) true)
                    (Tree.split
                      (Tree.witness (47 / 96) false)
                      (Tree.witness (-7 / 12) true))))))
            (Tree.witness (-109 / 192) true)))
        (Tree.witness (-13 / 24) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-96 / 31) true)
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-192 / 59) true))
                  (Tree.witness (-115 / 192) true))
                (Tree.witness (-96 / 29) true)))
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover0RLLRLRLRLLRR : Exterior true true true (⟨(3 / 4), (1), (-3 / 4), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true true true (⟨(3 / 4), (1), (-3 / 4), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 2 cover0RLLRLRLRLLRRTree (by decide +kernel)


private theorem cover0RLLRLRLRLLR : Exterior true true true (⟨(3 / 4), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(3 / 4), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(3 / 4), (1), (-1), (-3 / 4), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(3 / 4), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(3 / 4), (1), (-3 / 4), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(3 / 4), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 1 (hl.symm ▸ cover0RLLRLRLRLLRL) (hr.symm ▸ cover0RLLRLRLRLLRR)


private theorem cover0RLLRLRLRLL : Exterior true true true (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(1 / 2), (3 / 4), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(3 / 4), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 0 (hl.symm ▸ cover0RLLRLRLRLLL) (hr.symm ▸ cover0RLLRLRLRLLR)

private def cover0RLLRLRLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-55 / 96) true)
    (Tree.split
      (Tree.split
        (Tree.witness (-35 / 64) true)
        (Tree.split
          (Tree.witness (-103 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (7 / 16) false)
              (Tree.split
                (Tree.witness (7 / 16) false)
                (Tree.split
                  (Tree.witness (-113 / 192) true)
                  (Tree.witness (27 / 64) false))))
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.witness (-37 / 64) true)))

private theorem cover0RLLRLRLRLR : Exterior true true true (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true true true (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 cover0RLLRLRLRLRTree (by decide +kernel)


private theorem cover0RLLRLRLRL : Exterior true true true (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover0RLLRLRLRLL) (hr.symm ▸ cover0RLLRLRLRLR)

private def cover0RLLRLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 55) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-3) true)
              (Tree.witness (-37 / 64) true))
            (Tree.witness (-192 / 61) true))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (-24 / 7) true))))
      (Tree.witness (-24 / 7) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (96 / 5) false)
          (Tree.split
            (Tree.split
              (Tree.witness (16) false)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (16) false)))
        (Tree.split
          (Tree.witness (-53 / 96) true)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (192 / 13) false)
              (Tree.witness (-60607241 / 100000000) true)))))
      (Tree.split
        (Tree.witness (192 / 13) false)
        (Tree.split
          (Tree.witness (192 / 13) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (96 / 7) false))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (192 / 13) false))))))

private theorem cover0RLLRLRLRR : Exterior true true true (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) :=
  check_sound true true true (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) 4 cover0RLLRLRLRRTree (by decide +kernel)


private theorem cover0RLLRLRLR : Exterior true true true (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover0RLLRLRLRL) (hr.symm ▸ cover0RLLRLRLRR)


private theorem cover0RLLRLRL : Exterior true true true (⟨(1 / 2), (1), (-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(1 / 2), (1), (-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover0RLLRLRLL) (hr.symm ▸ cover0RLLRLRLR)

private def cover0RLLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1 / 2) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-64) false)
                  (Tree.witness (-35 / 64) true))
                (Tree.witness (-192) false))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (96) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (96) false))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.witness (96) false)
            (Tree.witness (-5 / 192) false)))
        (Tree.split
          (Tree.witness (-13 / 24) true)
          (Tree.split
            (Tree.witness (-91 / 192) true)
            (Tree.witness (-103 / 192) true)))))
    (Tree.split
      (Tree.witness (-113 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-96 / 29) true))
              (Tree.witness (-45 / 64) true))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.witness (-115 / 192) true))))

private theorem cover0RLLRLRR : Exterior true true true (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true true true (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 cover0RLLRLRRTree (by decide +kernel)


private theorem cover0RLLRLR : Exterior true true true (⟨(1 / 2), (1), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(1 / 2), (1), (-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(1 / 2), (1), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover0RLLRLRL) (hr.symm ▸ cover0RLLRLRR)


private theorem cover0RLLRL : Exterior true true true (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(0), (1 / 2), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(1 / 2), (1), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover0RLLRLL) (hr.symm ▸ cover0RLLRLR)

private def cover0RLLRRTree : Tree :=
  (Tree.witness (-53 / 96) true)

private theorem cover0RLLRR : Exterior true true true (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true true true (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 cover0RLLRRTree (by decide +kernel)


private theorem cover0RLLR : Exterior true true true (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover0RLLRL) (hr.symm ▸ cover0RLLRR)


private theorem cover0RLL : Exterior true true true (⟨(0), (1), (-1), (0), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) 3 = (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) 3 = (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(0), (1), (-1), (0), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) 3 (hl.symm ▸ cover0RLLL) (hr.symm ▸ cover0RLLR)

public theorem cover0RLL_checked : Exterior true true true (⟨(0), (1), (-1), (0), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) := cover0RLL
private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRRLTree : Tree :=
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
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-19 / 32) true))))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (31 / 192) false)
                  (Tree.witness (-1638027 / 6250000) true)))))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (15679283 / 100000000) false)))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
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
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 73) true)
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-115 / 192) true))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 37) true)
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-7 / 16), (-27 / 64), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-7 / 16), (-27 / 64), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 2 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true))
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
                  (Tree.split
                    (Tree.witness (-115 / 192) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.split
                  (Tree.witness (-19 / 32) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.split
                (Tree.split
                  (Tree.witness (-19 / 32) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-29 / 48) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-19 / 32) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true)))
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
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-115 / 192) true)))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.split
      (Tree.witness (64 / 13) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-29 / 48) true)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.witness (64 / 13) true)
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (64 / 13) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.witness (25000000 / 5300587) true)))))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRRRLLLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (33 / 64), (7 / 32), (15 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (33 / 64), (7 / 32), (15 / 64)⟩ : Box) 1 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRRRLLLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRRRLLLRTree : Tree :=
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
          (Tree.witness (-13 / 48) true))
        (Tree.witness (15679283 / 100000000) false)))
    (Tree.split
      (Tree.split
        (Tree.witness (64 / 13) true)
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.witness (-115 / 192) true)
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRRRLLLR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (33 / 64), (7 / 32), (15 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (33 / 64), (7 / 32), (15 / 64)⟩ : Box) 1 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRRRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRRRLLL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (33 / 64), (7 / 32), (15 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (33 / 64), (7 / 32), (15 / 64)⟩ : Box) 0 = (⟨(-11 / 64), (-21 / 128), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (33 / 64), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (33 / 64), (7 / 32), (15 / 64)⟩ : Box) 0 = (⟨(-21 / 128), (-5 / 32), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (33 / 64), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (33 / 64), (7 / 32), (15 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRRRLLLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRRRLLLR)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRRRLLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRRRLLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (33 / 64), (15 / 64), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (33 / 64), (15 / 64), (1 / 4)⟩ : Box) 0 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRRRLL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (33 / 64), (7 / 32), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (33 / 64), (7 / 32), (1 / 4)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (33 / 64), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (33 / 64), (7 / 32), (1 / 4)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (33 / 64), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (33 / 64), (7 / 32), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRRRLLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRRRLLR)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRRRLRTree : Tree :=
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
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (15679283 / 100000000) false)))
                  (Tree.witness (64 / 13) true))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false))))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRRRLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (33 / 64), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (33 / 64), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 4 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRRRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (33 / 64), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (33 / 64), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRRRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRRRLR)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-115 / 192) true))))
            (Tree.split
              (Tree.witness (-115 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-19 / 32) true)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-1638027 / 6250000) true)))))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-17 / 64) true)
                    (Tree.witness (-60607241 / 100000000) true))))))
          (Tree.witness (-19 / 32) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-115 / 192) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (24 / 5) true)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-29 / 48) true))
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-115 / 192) true)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (15679283 / 100000000) false))))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-113 / 192) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-115 / 192) true))
                (Tree.witness (-115 / 192) true))
              (Tree.witness (-1638027 / 6250000) true)))))
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-13 / 48) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.witness (-115 / 192) true))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true)))))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRRRRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (1 / 2), (33 / 64), (7 / 32), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (1 / 2), (33 / 64), (7 / 32), (1 / 4)⟩ : Box) 4 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRRRRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRRRRRLTree : Tree :=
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
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.witness (-192 / 73) true))))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-115 / 192) true)))))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-192 / 73) true))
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
                  (Tree.witness (-19 / 32) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-115 / 192) true)
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (24 / 5) true)))
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-19 / 32) true)))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-17 / 64) true))
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-29 / 48) true)))
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRRRRRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (33 / 64), (17 / 32), (7 / 32), (15 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (33 / 64), (17 / 32), (7 / 32), (15 / 64)⟩ : Box) 0 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRRRRRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-13 / 48) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-17 / 64) true)
                    (Tree.witness (15679283 / 100000000) false)))))
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-13 / 48) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-1638027 / 6250000) true)))
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.split
                      (Tree.witness (-115 / 192) true)
                      (Tree.witness (-1638027 / 6250000) true)))
                  (Tree.split
                    (Tree.witness (-115 / 192) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-1638027 / 6250000) true)))))
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-115 / 192) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-115 / 192) true)
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-1638027 / 6250000) true)))
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-1638027 / 6250000) true)))))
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
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.witness (-115 / 192) true)
            (Tree.witness (-1638027 / 6250000) true))))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRRRRRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (33 / 64), (17 / 32), (15 / 64), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (33 / 64), (17 / 32), (15 / 64), (1 / 4)⟩ : Box) 0 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRRRRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (33 / 64), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (33 / 64), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (33 / 64), (17 / 32), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (33 / 64), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (33 / 64), (17 / 32), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (33 / 64), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRRRRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRRRRRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRRRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (1 / 2), (33 / 64), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (33 / 64), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRRRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRRRRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-27 / 64), (-13 / 32), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-27 / 64), (-13 / 32), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 2 = (⟨(-11 / 64), (-5 / 32), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-27 / 64), (-13 / 32), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 2 = (⟨(-11 / 64), (-5 / 32), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-27 / 64), (-13 / 32), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRRRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 1 = (⟨(-11 / 64), (-5 / 32), (-7 / 16), (-27 / 64), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 1 = (⟨(-11 / 64), (-5 / 32), (-27 / 64), (-13 / 32), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRRR)

public theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRR_checked : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) := cover5LLRRRRRLRLRLRLLLLRLRRRRLRLLRLRR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLLTree : Tree :=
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
                    (Tree.witness (25000000 / 5300587) true))))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (15679283 / 100000000) false)))))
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
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (25000000 / 5300587) true))))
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
              (Tree.witness (15679283 / 100000000) false)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (131 / 256), (525 / 1024), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (131 / 256), (525 / 1024), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLLTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLL_checked : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (131 / 256), (525 / 1024), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRLLL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-60607241 / 100000000) true)))))
          (Tree.witness (-50000000 / 38852541) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (-50000000 / 18699419) true)))
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-50000000 / 18699419) true))
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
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
                          (Tree.split
                            (Tree.witness (-50000000 / 18699419) true)
                            (Tree.witness (25000000 / 5300587) true))
                          (Tree.split
                            (Tree.witness (-50000000 / 18699419) true)
                            (Tree.witness (25000000 / 5300587) true)))
                        (Tree.witness (25000000 / 5300587) true)))
                    (Tree.witness (-50000000 / 18699419) true))
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.split
                        (Tree.witness (-50000000 / 38852541) false)
                        (Tree.witness (25000000 / 5300587) true))))))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-50000000 / 18699419) true))))))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLLLLL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (9 / 16), (73 / 128), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (9 / 16), (73 / 128), (1 / 4), (17 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLLLLRLTree : Tree :=
  (Tree.witness (-50000000 / 38852541) false)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLLLLRL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLLLLRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-50000000 / 18699419) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.witness (-50000000 / 18699419) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLLLLRRL : Exterior false true false (⟨(-3 / 16), (-47 / 256), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-47 / 256), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLLLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLLLLRRRTree : Tree :=
  (Tree.split
    (Tree.witness (-50000000 / 18699419) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-50000000 / 38852541) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) true)
                      (Tree.split
                        (Tree.witness (-50000000 / 18699419) true)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (25000000 / 5300587) true)
                            (Tree.split
                              (Tree.witness (-50000000 / 38852541) false)
                              (Tree.witness (25000000 / 5300587) true)))
                          (Tree.witness (-50000000 / 18699419) true))))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-192 / 149) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-50000000 / 38852541) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (25000000 / 5300587) true)
                          (Tree.witness (-50000000 / 38852541) false))
                        (Tree.witness (25000000 / 5300587) true)))
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (-50000000 / 38852541) false))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (25000000 / 5300587) true))))
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.split
                      (Tree.witness (-50000000 / 38852541) false)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.split
                          (Tree.witness (25000000 / 5300587) true)
                          (Tree.witness (-50000000 / 38852541) false))))))
                (Tree.witness (-50000000 / 38852541) false))))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (-17 / 64) true))
                (Tree.witness (-50000000 / 18699419) true)))))
        (Tree.witness (-50000000 / 18699419) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLLLLRRR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLLLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLLLLRR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 0 = (⟨(-3 / 16), (-47 / 256), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 0 = (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLLLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLLLLR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 4 = (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 4 = (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLLLL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 3 = (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (9 / 16), (73 / 128), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 3 = (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLLLRTree : Tree :=
  (Tree.witness (-50000000 / 18699419) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLLLR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (67 / 128), (17 / 32), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (67 / 128), (17 / 32), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLLL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 2 = (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 2 = (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (67 / 128), (17 / 32), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLLRLL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (9 / 16), (73 / 128), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (9 / 16), (73 / 128), (1 / 4), (17 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-50000000 / 38852541) false)))
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.split
                        (Tree.witness (-50000000 / 38852541) false)
                        (Tree.witness (25000000 / 5300587) true)))
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-50000000 / 38852541) false))))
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
                            (Tree.witness (-17 / 64) true)
                            (Tree.witness (25000000 / 5300587) true)))
                        (Tree.witness (25000000 / 5300587) true))))
                  (Tree.witness (25000000 / 5300587) true)))))
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-50000000 / 38852541) false)))))))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (25000000 / 5300587) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLLRLR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLLRL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 3 = (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (9 / 16), (73 / 128), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 3 = (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLLRRTree : Tree :=
  (Tree.witness (-50000000 / 38852541) false)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLLRR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLLR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 2 = (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 2 = (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 1 = (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 1 = (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLLR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLL_checked : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLL
private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-13 / 48) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (29 / 192) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.split
                (Tree.witness (-119 / 192) true)
                (Tree.witness (29 / 192) false))))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-59 / 96) true)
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
              (Tree.witness (-13 / 48) true)
              (Tree.witness (-60607241 / 100000000) true)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-5 / 8) true))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.witness (-13 / 48) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-13 / 48) true)
              (Tree.witness (-59 / 96) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLRL : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-3 / 8), (-47 / 128), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-3 / 8), (-47 / 128), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-119 / 192) true)
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.witness (-119 / 192) true))
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.witness (-119 / 192) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-119 / 192) true)
                      (Tree.witness (29 / 192) false))
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.witness (-119 / 192) true))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-13 / 48) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-13 / 48) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-13 / 48) true)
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
              (Tree.witness (-53 / 192) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLRRLL : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (19 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (15679283 / 100000000) false)
    (Tree.split
      (Tree.split
        (Tree.witness (-13 / 48) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (29 / 192) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (29 / 192) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-5 / 8) true)
              (Tree.witness (-13 / 48) true))
            (Tree.split
              (Tree.witness (7 / 48) false)
              (Tree.witness (-1638027 / 6250000) true)))))
      (Tree.split
        (Tree.witness (29 / 192) false)
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (-119 / 192) true)
            (Tree.witness (15679283 / 100000000) false))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLRRLR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLRRL : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-21 / 128), (-5 / 32), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 3 = (⟨(-21 / 128), (-5 / 32), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-21 / 128), (-5 / 32), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 3 = (⟨(-21 / 128), (-5 / 32), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-21 / 128), (-5 / 32), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLRRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLRRRTree : Tree :=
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
                (Tree.witness (-5 / 8) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-119 / 192) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.witness (-119 / 192) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-13 / 48) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-119 / 192) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-5 / 8) true))
                  (Tree.witness (-5 / 8) true))))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-119 / 192) true)
              (Tree.witness (7 / 48) false))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLRRR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-47 / 128), (-23 / 64), (69 / 128), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-47 / 128), (-23 / 64), (69 / 128), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLRR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-47 / 128), (-23 / 64), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-21 / 128), (-5 / 32), (-47 / 128), (-23 / 64), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 2 = (⟨(-21 / 128), (-5 / 32), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-21 / 128), (-5 / 32), (-47 / 128), (-23 / 64), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 2 = (⟨(-21 / 128), (-5 / 32), (-47 / 128), (-23 / 64), (69 / 128), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-21 / 128), (-5 / 32), (-47 / 128), (-23 / 64), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-21 / 128), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 1 = (⟨(-21 / 128), (-5 / 32), (-3 / 8), (-47 / 128), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-21 / 128), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 1 = (⟨(-21 / 128), (-5 / 32), (-47 / 128), (-23 / 64), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-21 / 128), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLRR)

public theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLR_checked : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLR
private def cover5LLRRRRRRRLRLLLRRRLRLLLLLLTree : Tree :=
  (Tree.witness (15679283 / 100000000) false)

private theorem cover5LLRRRRRRRLRLLLRRRLRLLLLLL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRRRLRLLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRRRLRLLLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.witness (25 / 192) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.split
              (Tree.witness (9 / 64) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (-55 / 192) true)
                    (Tree.witness (-119 / 192) true)))
                (Tree.witness (13 / 96) false))))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-29 / 96) true))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRRRLRLLLLLRLL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-3 / 8), (-11 / 32), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-3 / 8), (-11 / 32), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRRRLRLLLLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRRRLRLLLLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (13 / 96) false)
        (Tree.split
          (Tree.witness (192 / 43) true)
          (Tree.split
            (Tree.witness (-19 / 64) true)
            (Tree.witness (32 / 7) true))))
      (Tree.witness (9 / 64) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-9 / 32) true)
                      (Tree.witness (192 / 43) true))
                    (Tree.witness (25 / 192) false)))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-61 / 96) true))
            (Tree.witness (-61 / 96) true))
          (Tree.witness (-41 / 64) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-55 / 192) true)
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.split
                (Tree.witness (192 / 43) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (32 / 7) true)
                        (Tree.witness (-60607241 / 100000000) true))
                      (Tree.witness (-31 / 48) true))
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-19 / 64) true)))))
          (Tree.split
            (Tree.split
              (Tree.witness (-55 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-61 / 192) true))
                (Tree.split
                  (Tree.witness (-5 / 8) true)
                  (Tree.witness (-5 / 16) true))))
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.split
                  (Tree.witness (1 / 8) false)
                  (Tree.witness (-19 / 64) true)))
              (Tree.split
                (Tree.witness (-5 / 8) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (-7 / 24) true)
                    (Tree.witness (-41 / 64) true))))))))
      (Tree.split
        (Tree.witness (25 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-9 / 32) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (25 / 192) false)
                  (Tree.witness (-19 / 64) true))
                (Tree.witness (25 / 192) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (13 / 96) false)
                        (Tree.witness (-41 / 64) true))
                      (Tree.witness (-41 / 64) true))
                    (Tree.witness (-41 / 64) true))
                  (Tree.witness (-7 / 24) true))
                (Tree.split
                  (Tree.witness (25 / 192) false)
                  (Tree.witness (-7 / 24) true)))))
          (Tree.witness (25 / 192) false)))))

private theorem cover5LLRRRRRRRLRLLLRRRLRLLLLLRLR : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-11 / 32), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-11 / 32), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRRRLRLLLLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRRRLRLLLLLRL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 1 = (⟨(-1 / 8), (-3 / 32), (-3 / 8), (-11 / 32), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 1 = (⟨(-1 / 8), (-3 / 32), (-11 / 32), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-3 / 32), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRRRLRLLLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRRRLRLLLLLRLR)

private def cover5LLRRRRRRRLRLLLRRRLRLLLLLRRTree : Tree :=
  (Tree.split
    (Tree.witness (25 / 192) false)
    (Tree.split
      (Tree.witness (23 / 192) false)
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (25 / 192) false)
              (Tree.split
                (Tree.witness (1 / 8) false)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (11 / 96) false)))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRRRLRLLLRRRLRLLLLLRR : Exterior false true false (⟨(-3 / 32), (-1 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 32), (-1 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRRRLRLLLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRRRLRLLLLLR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 0 = (⟨(-1 / 8), (-3 / 32), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 0 = (⟨(-3 / 32), (-1 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRRRLRLLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRRRLRLLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRRRLRLLLLL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (3 / 8)⟩ : Box) 4 = (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (3 / 8)⟩ : Box) 4 = (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (3 / 8)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRRRLRLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRRRLRLLLLLR)

private def cover5LLRRRRRRRLRLLLRRRLRLLLLRTree : Tree :=
  (Tree.witness (25 / 192) false)

private theorem cover5LLRRRRRRRLRLLLRRRLRLLLLR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRRRLRLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRRRLRLLLL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 3 = (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 3 = (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRRRLRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRRRLRLLLLR)

private def cover5LLRRRRRRRLRLLLRRRLRLLLRLLTree : Tree :=
  (Tree.witness (-60607241 / 100000000) true)

private theorem cover5LLRRRRRRRLRLLLRRRLRLLLRLL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRRRLRLLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRRRLRLLLRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-19 / 64) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-7 / 24) true)))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-61 / 96) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.split
          (Tree.witness (-19 / 64) true)
          (Tree.split
            (Tree.witness (-59 / 192) true)
            (Tree.split
              (Tree.witness (-19 / 64) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-61 / 192) true)))))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (13 / 96) false)
            (Tree.split
              (Tree.witness (25 / 192) false)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.witness (-55 / 192) true)
          (Tree.split
            (Tree.witness (-29 / 96) true)
            (Tree.split
              (Tree.witness (-7 / 24) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-5 / 16) true))
                (Tree.witness (25 / 192) false)))))))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-29 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-61 / 192) true)))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-29 / 96) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-7 / 24) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-5 / 16) true))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-59 / 192) true)))
              (Tree.witness (-61 / 96) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-7 / 24) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-41 / 64) true))))))

private theorem cover5LLRRRRRRRLRLLLRRRLRLLLRLRLL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-3 / 8), (-11 / 32), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-3 / 8), (-11 / 32), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRRRLRLLLRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRRRLRLLLRLRLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-60607241 / 100000000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-61 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-19 / 64) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-5 / 16) true)))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-59 / 192) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (-119 / 192) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-29 / 96) true)
                  (Tree.witness (-61 / 96) true))
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-59 / 192) true)))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5LLRRRRRRRLRLLLRRRLRLLLRLRLRLL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (3 / 8)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRRRLRLLLRLRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRRRLRLLLRLRLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-60607241 / 100000000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-7 / 24) true)
                  (Tree.witness (-61 / 96) true))
                (Tree.witness (-41 / 64) true))
              (Tree.witness (-59 / 192) true))
            (Tree.split
              (Tree.witness (13 / 96) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-29 / 96) true))
            (Tree.split
              (Tree.witness (-31 / 48) true)
              (Tree.witness (-19 / 64) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-29 / 96) true)
                  (Tree.split
                    (Tree.witness (-7 / 24) true)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.split
                  (Tree.witness (-19 / 64) true)
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.split
              (Tree.witness (-125 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-19 / 64) true)
                  (Tree.split
                    (Tree.witness (-55 / 192) true)
                    (Tree.witness (-41 / 64) true)))
                (Tree.split
                  (Tree.witness (-7 / 24) true)
                  (Tree.witness (-31 / 48) true)))))
          (Tree.witness (-41 / 64) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-29 / 96) true))
            (Tree.witness (1 / 8) false))
          (Tree.witness (-31 / 48) true))
        (Tree.witness (-31 / 48) true))))

private theorem cover5LLRRRRRRRLRLLLRRRLRLLLRLRLRLR : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRRRLRLLLRLRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRRRLRLLLRLRLRL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 3 = (⟨(-1 / 8), (-3 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 3 = (⟨(-1 / 8), (-3 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-3 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRRRLRLLLRLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRRRLRLLLRLRLRLR)

private def cover5LLRRRRRRRLRLLLRRRLRLLLRLRLRRTree : Tree :=
  (Tree.witness (-41 / 64) true)

private theorem cover5LLRRRRRRRLRLLLRRRLRLLLRLRLRR : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRRRLRLLLRLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRRRLRLLLRLRLR : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-11 / 32), (-5 / 16), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-11 / 32), (-5 / 16), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 2 = (⟨(-1 / 8), (-3 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-11 / 32), (-5 / 16), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 2 = (⟨(-1 / 8), (-3 / 32), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-3 / 32), (-11 / 32), (-5 / 16), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRRRLRLLLRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRRRLRLLLRLRLRR)


private theorem cover5LLRRRRRRRLRLLLRRRLRLLLRLRL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 1 = (⟨(-1 / 8), (-3 / 32), (-3 / 8), (-11 / 32), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 1 = (⟨(-1 / 8), (-3 / 32), (-11 / 32), (-5 / 16), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-3 / 32), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRRRLRLLLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRRRLRLLLRLRLR)

private def cover5LLRRRRRRRLRLLLRRRLRLLLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-29 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (1 / 8) false))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (1 / 8) false)))
        (Tree.witness (1 / 8) false))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.witness (-125 / 192) true))

private theorem cover5LLRRRRRRRLRLLLRRRLRLLLRLRR : Exterior false true false (⟨(-3 / 32), (-1 / 16), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 32), (-1 / 16), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRRRLRLLLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRRRLRLLLRLR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 0 = (⟨(-1 / 8), (-3 / 32), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 0 = (⟨(-3 / 32), (-1 / 16), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRRRLRLLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRRRLRLLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRRRLRLLLRL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (1 / 4), (3 / 8)⟩ : Box) 4 = (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (1 / 4), (3 / 8)⟩ : Box) 4 = (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (1 / 4), (3 / 8)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRRRLRLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRRRLRLLLRLR)

private def cover5LLRRRRRRRLRLLLRRRLRLLLRRLTree : Tree :=
  (Tree.witness (15679283 / 100000000) false)

private theorem cover5LLRRRRRRRLRLLLRRRLRLLLRRL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (1 / 4), (5 / 16)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRRRLRLLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRRRLRLLLRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.witness (-55 / 192) true)
          (Tree.witness (15679283 / 100000000) false)))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-61 / 96) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-55 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-41 / 64) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (13 / 96) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-19 / 64) true))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-19 / 64) true)))))
          (Tree.split
            (Tree.witness (13 / 96) false)
            (Tree.split
              (Tree.witness (1 / 8) false)
              (Tree.witness (-60607241 / 100000000) true)))))
      (Tree.witness (25 / 192) false)))

private theorem cover5LLRRRRRRRLRLLLRRRLRLLLRRRLL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-3 / 8), (-11 / 32), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-3 / 8), (-11 / 32), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRRRLRLLLRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRRRLRLLLRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (13 / 96) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-41 / 64) true)
                  (Tree.witness (-7 / 24) true))
                (Tree.witness (25 / 192) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-31 / 48) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-7 / 24) true)
                      (Tree.split
                        (Tree.witness (-55 / 192) true)
                        (Tree.split
                          (Tree.witness (-61 / 96) true)
                          (Tree.witness (25 / 192) false))))
                    (Tree.witness (1 / 8) false)))
                (Tree.witness (1 / 8) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-7 / 24) true)
                        (Tree.witness (-125 / 192) true))
                      (Tree.witness (-125 / 192) true))
                    (Tree.witness (-125 / 192) true)))
                (Tree.witness (25 / 192) false))))
          (Tree.witness (1 / 8) false)))
      (Tree.witness (1 / 8) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (-55 / 192) true)
                    (Tree.witness (-125 / 192) true)))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (-55 / 192) true)
                    (Tree.witness (-31 / 48) true))))
              (Tree.witness (-21 / 32) true))
            (Tree.witness (-21 / 32) true))
          (Tree.witness (-127 / 192) true)))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.witness (13 / 96) false)
            (Tree.witness (-125 / 192) true))
          (Tree.witness (-125 / 192) true)))))

private theorem cover5LLRRRRRRRLRLLLRRRLRLLLRRRLR : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-11 / 32), (-5 / 16), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-11 / 32), (-5 / 16), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRRRLRLLLRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRRRLRLLLRRRL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 1 = (⟨(-1 / 8), (-3 / 32), (-3 / 8), (-11 / 32), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 1 = (⟨(-1 / 8), (-3 / 32), (-11 / 32), (-5 / 16), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-3 / 32), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRRRLRLLLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRRRLRLLLRRRLR)

private def cover5LLRRRRRRRLRLLLRRRLRLLLRRRRTree : Tree :=
  (Tree.witness (23 / 192) false)

private theorem cover5LLRRRRRRRLRLLLRRRLRLLLRRRR : Exterior false true false (⟨(-3 / 32), (-1 / 16), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 32), (-1 / 16), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRRRLRLLLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRRRLRLLLRRR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 0 = (⟨(-1 / 8), (-3 / 32), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 0 = (⟨(-3 / 32), (-1 / 16), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRRRLRLLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRRRLRLLLRRRR)


private theorem cover5LLRRRRRRRLRLLLRRRLRLLLRR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 4 = (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 4 = (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRRRLRLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRRRLRLLLRRR)


private theorem cover5LLRRRRRRRLRLLLRRRLRLLLR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 3 = (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 3 = (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRRRLRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRRRLRLLLRR)


private theorem cover5LLRRRRRRRLRLLLRRRLRLLL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 2 = (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 2 = (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRRRLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRRRLRLLLR)

private def cover5LLRRRRRRRLRLLLRRRLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-2 / 3) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (32 / 7) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (192 / 43) true))
                (Tree.split
                  (Tree.witness (-21 / 32) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (32 / 7) true)
                        (Tree.split
                          (Tree.witness (32 / 7) true)
                          (Tree.split
                            (Tree.witness (-125 / 192) true)
                            (Tree.witness (192 / 43) true))))
                      (Tree.witness (192 / 41) true))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (1 / 8) false)
                        (Tree.witness (-31 / 48) true))
                      (Tree.witness (-125 / 192) true))))))
            (Tree.witness (32 / 7) true))
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 8) false)
              (Tree.witness (-125 / 192) true))
            (Tree.witness (-127 / 192) true))))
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
                      (Tree.witness (25 / 192) false)
                      (Tree.witness (48 / 11) true))
                    (Tree.witness (23 / 192) false)))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.split
              (Tree.witness (25 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (32 / 7) true))
                (Tree.witness (1 / 8) false))))
          (Tree.witness (15679283 / 100000000) false))))
    (Tree.split
      (Tree.witness (-41 / 64) true)
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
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
                            (Tree.split
                              (Tree.split
                                (Tree.split
                                  (Tree.witness (13 / 96) false)
                                  (Tree.witness (-125 / 192) true))
                                (Tree.witness (-21 / 32) true))
                              (Tree.witness (-21 / 32) true)))
                          (Tree.witness (25 / 192) false))
                        (Tree.witness (-127 / 192) true))
                      (Tree.witness (-127 / 192) true))
                    (Tree.witness (-2 / 3) true)))
                (Tree.witness (25 / 192) false))
              (Tree.witness (-43 / 64) true))
            (Tree.witness (-65 / 96) true))
          (Tree.witness (-131 / 192) true)))))

private theorem cover5LLRRRRRRRLRLLLRRRLRLLR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRRRLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRRRLRLL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 1 = (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 1 = (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRRRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRRRLRLLR)

private def cover5LLRRRRRRRLRLLLRRRLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (23 / 192) false)
    (Tree.split
      (Tree.witness (7 / 64) false)
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRRRLRLR : Exterior false true false (⟨(-1 / 16), (0), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 16), (0), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRRRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRRRLRL : Exterior false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 0 = (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 0 = (⟨(-1 / 16), (0), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRRRLRLR)

public theorem cover5LLRRRRRRRLRLLLRRRLRL_checked : Exterior false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) := cover5LLRRRRRRRLRLLLRRRLRL
private def cover7RRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-13 / 16) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (13 / 64) false)
                  (Tree.witness (-5 / 6) true))
                (Tree.witness (-83 / 96) true))
              (Tree.witness (-173 / 192) true)))
          (Tree.split
            (Tree.witness (-23 / 32) true)
            (Tree.witness (37 / 192) false)))
        (Tree.split
          (Tree.witness (-55 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (15 / 64) false)
              (Tree.witness (-79 / 96) true))
            (Tree.split
              (Tree.witness (41 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-15 / 16) true)
                    (Tree.witness (1 / 6) false))
                  (Tree.split
                    (Tree.witness (-61 / 64) true)
                    (Tree.witness (3 / 16) false)))
                (Tree.witness (-179 / 192) true))))))
      (Tree.split
        (Tree.split
          (Tree.witness (-169 / 192) true)
          (Tree.split
            (Tree.witness (-149 / 192) true)
            (Tree.witness (3 / 16) false)))
        (Tree.split
          (Tree.witness (-187 / 192) true)
          (Tree.split
            (Tree.witness (-51 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.witness (13 / 64) false)
                (Tree.witness (-89 / 96) true))
              (Tree.witness (-187 / 192) true))))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-181 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-83 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-31 / 32) true)
                    (Tree.witness (8 / 5) false))
                  (Tree.witness (-185 / 192) true))
                (Tree.witness (-31 / 32) true)))
            (Tree.witness (-173 / 192) true)))
        (Tree.witness (-89 / 96) true))
      (Tree.witness (-179 / 192) true)))

private theorem cover7RRLL : Exterior false false false (⟨(0), (1), (0), (1), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) :=
  check_sound false false false (⟨(0), (1), (0), (1), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 4 cover7RRLLTree (by decide +kernel)

public theorem cover7RRLL_checked : Exterior false false false (⟨(0), (1), (0), (1), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) := cover7RRLL

end CFM.Six.PhaseCover
