module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover1RLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-55 / 96) true)
          (Tree.split
            (Tree.witness (-91 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-85 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-9 / 16) true)
                    (Tree.witness (1 / 12) false))
                  (Tree.witness (-49 / 96) true)))
              (Tree.witness (-23 / 48) true))))
        (Tree.witness (-53 / 96) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-113 / 192) true)
                    (Tree.witness (11 / 16) false))
                  (Tree.witness (-53 / 96) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-113 / 192) true)
                    (Tree.witness (21 / 32) false))
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (41 / 64) false))))
              (Tree.split
                (Tree.witness (-53 / 96) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (131 / 192) false))
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.split
                      (Tree.witness (47 / 64) false)
                      (Tree.witness (192 / 137) true)))
                  (Tree.witness (-35 / 64) true))
                (Tree.witness (64 / 45) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.split
                      (Tree.witness (-55 / 96) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-13 / 24) true)
                          (Tree.witness (-55 / 96) true))
                        (Tree.witness (-60607241 / 100000000) true))))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.split
                  (Tree.witness (3) false)
                  (Tree.witness (-60607241 / 100000000) true))))))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.witness (-103 / 192) true))

private theorem cover1RLLLLL : Exterior true true false (⟨(0), (1 / 2), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true true false (⟨(0), (1 / 2), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 cover1RLLLLLTree (by decide +kernel)

private def cover1RLLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1 / 2) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-17 / 32) true)
                (Tree.witness (3 / 64) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-17 / 32) true)
                  (Tree.witness (32 / 9) false))
                (Tree.witness (1 / 24) false))
              (Tree.split
                (Tree.witness (-55 / 96) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-91 / 192) true)
                      (Tree.split
                        (Tree.witness (1 / 16) false)
                        (Tree.witness (-35 / 64) true)))
                    (Tree.witness (-33 / 64) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (5 / 96) false)
                      (Tree.split
                        (Tree.witness (5 / 96) false)
                        (Tree.split
                          (Tree.witness (-7 / 12) true)
                          (Tree.witness (7 / 192) false))))
                    (Tree.witness (1 / 16) false))))))
          (Tree.split
            (Tree.witness (5 / 64) false)
            (Tree.split
              (Tree.witness (7 / 96) false)
              (Tree.witness (-33 / 64) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (5 / 96) false)
              (Tree.split
                (Tree.witness (-192 / 103) true)
                (Tree.witness (1 / 32) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 25) false)
                (Tree.witness (1 / 32) false))
              (Tree.split
                (Tree.witness (64 / 19) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (3 / 64) false)
                      (Tree.split
                        (Tree.witness (3 / 64) false)
                        (Tree.witness (-192 / 89) true)))
                    (Tree.witness (5 / 96) false))
                  (Tree.witness (32 / 11) false)))))
          (Tree.split
            (Tree.witness (7 / 96) false)
            (Tree.split
              (Tree.witness (1 / 16) false)
              (Tree.split
                (Tree.witness (-7 / 12) true)
                (Tree.witness (5 / 192) false)))))))
    (Tree.split
      (Tree.witness (-115 / 192) true)
      (Tree.split
        (Tree.witness (-47 / 96) true)
        (Tree.split
          (Tree.witness (-192 / 91) true)
          (Tree.witness (-31 / 64) true)))))

private theorem cover1RLLLLRLL : Exterior true true false (⟨(1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true true false (⟨(1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 cover1RLLLLRLLTree (by decide +kernel)

private def cover1RLLLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192 / 53) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 25) false)
                (Tree.witness (192 / 139) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 139) true)
                    (Tree.witness (-107 / 192) true))
                  (Tree.split
                    (Tree.witness (48 / 35) true)
                    (Tree.witness (3) false)))))
            (Tree.witness (64 / 19) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (7 / 96) false))
              (Tree.witness (-55 / 96) true))
            (Tree.witness (192 / 59) false)))
        (Tree.witness (16 / 5) false)))
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.witness (-115 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-107 / 192) true)
                  (Tree.witness (192 / 65) false)))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.split
              (Tree.witness (96 / 29) false)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover1RLLLLRLR : Exterior true true false (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true true false (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 cover1RLLLLRLRTree (by decide +kernel)


private theorem cover1RLLLLRL : Exterior true true false (⟨(1 / 2), (1), (-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(1 / 2), (1), (-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover1RLLLLRLL) (hr.symm ▸ cover1RLLLLRLR)

private def cover1RLLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-89 / 192) true)
            (Tree.witness (-101 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 192) false)
              (Tree.split
                (Tree.witness (1 / 192) false)
                (Tree.witness (-101 / 192) true)))
            (Tree.witness (-5 / 192) false))))
      (Tree.witness (-7 / 12) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (32 / 11) false)
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover1RLLLLRR : Exterior true true false (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true true false (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 cover1RLLLLRRTree (by decide +kernel)


private theorem cover1RLLLLR : Exterior true true false (⟨(1 / 2), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(1 / 2), (1), (-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(1 / 2), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover1RLLLLRL) (hr.symm ▸ cover1RLLLLRR)


private theorem cover1RLLLL : Exterior true true false (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(0), (1 / 2), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(1 / 2), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover1RLLLLL) (hr.symm ▸ cover1RLLLLR)

private def cover1RLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-25 / 64) true)
      (Tree.split
        (Tree.witness (-23 / 48) true)
        (Tree.witness (-47 / 96) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (2 / 3) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (67 / 96) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (125 / 192) false)
                    (Tree.split
                      (Tree.witness (2 / 3) false)
                      (Tree.split
                        (Tree.witness (-15 / 32) true)
                        (Tree.witness (127 / 192) false))))
                  (Tree.witness (-73 / 192) true)))
              (Tree.witness (125 / 192) false))
            (Tree.split
              (Tree.split
                (Tree.witness (7 / 192) false)
                (Tree.split
                  (Tree.witness (-15 / 32) true)
                  (Tree.witness (-89 / 192) true)))
              (Tree.split
                (Tree.witness (133 / 192) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (31 / 48) false)
                    (Tree.split
                      (Tree.witness (21 / 32) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (3 / 64) false)
                          (Tree.witness (-60607241 / 100000000) true))
                        (Tree.witness (127 / 192) false))))
                  (Tree.witness (5 / 8) false))))))
        (Tree.split
          (Tree.witness (-19 / 48) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-5 / 12) true)
              (Tree.witness (7 / 12) false))
            (Tree.witness (-23 / 64) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-49 / 96) true)
              (Tree.witness (113 / 192) false))
            (Tree.split
              (Tree.witness (-13 / 24) true)
              (Tree.split
                (Tree.witness (39 / 64) false)
                (Tree.witness (-19 / 32) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-95 / 192) true)
                  (Tree.witness (-15 / 32) true))
                (Tree.witness (-107 / 192) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (24 / 19) true)
                  (Tree.witness (55 / 96) false))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (55 / 96) false))))
            (Tree.split
              (Tree.witness (-103 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (59 / 96) false))
                (Tree.witness (-60607241 / 100000000) true)))))
        (Tree.split
          (Tree.witness (55 / 96) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-31 / 64) true)
              (Tree.witness (103 / 192) false))
            (Tree.split
              (Tree.witness (-101 / 192) true)
              (Tree.witness (109 / 192) false)))))))

private theorem cover1RLLLRLL : Exterior true true false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true true false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 cover1RLLLRLLTree (by decide +kernel)

private def cover1RLLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (1 / 24) false)
      (Tree.witness (-95 / 192) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (131 / 192) false)
            (Tree.witness (131 / 192) false))
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 32) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (65 / 96) false)
                    (Tree.witness (1 / 24) false))
                  (Tree.witness (1 / 192) false))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (21 / 32) false))))
            (Tree.split
              (Tree.witness (-1 / 192) false)
              (Tree.split
                (Tree.witness (7 / 192) false)
                (Tree.witness (-121 / 192) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (-7 / 16) true)
            (Tree.split
              (Tree.witness (-33 / 64) true)
              (Tree.witness (29 / 48) false)))
          (Tree.witness (-1 / 64) false)))
      (Tree.split
        (Tree.witness (-109 / 192) true)
        (Tree.witness (-101 / 192) true))))

private theorem cover1RLLLRLR : Exterior true true false (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true true false (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 cover1RLLLRLRTree (by decide +kernel)


private theorem cover1RLLLRL : Exterior true true false (⟨(0), (1 / 2), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(0), (1 / 2), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover1RLLLRLL) (hr.symm ▸ cover1RLLLRLR)

private def cover1RLLLRRLLTree : Tree :=
  (Tree.split
    (Tree.witness (1 / 64) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-83 / 192) true)
              (Tree.split
                (Tree.witness (-47 / 96) true)
                (Tree.witness (-23 / 48) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-47 / 96) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-89 / 192) true)
                      (Tree.split
                        (Tree.witness (5 / 192) false)
                        (Tree.witness (-95 / 192) true)))
                    (Tree.witness (-31 / 64) true)))
                (Tree.witness (-85 / 192) true))
              (Tree.witness (-31 / 64) true)))
          (Tree.witness (-91 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 48) false)
              (Tree.witness (-50000000 / 18699419) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 83) true)
                    (Tree.witness (7 / 192) false))
                  (Tree.witness (-16 / 7) true))
                (Tree.witness (-1 / 64) false))
              (Tree.witness (-50000000 / 18699419) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-1 / 96) false)
              (Tree.split
                (Tree.witness (-23 / 48) true)
                (Tree.witness (-1 / 96) false)))
            (Tree.split
              (Tree.witness (1 / 96) false)
              (Tree.split
                (Tree.witness (-17 / 32) true)
                (Tree.witness (-95 / 192) true))))))
      (Tree.split
        (Tree.witness (-89 / 192) true)
        (Tree.witness (-1 / 192) false))))

private theorem cover1RLLLRRLL : Exterior true true false (⟨(1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true true false (⟨(1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 cover1RLLLRRLLTree (by decide +kernel)

private def cover1RLLLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (7 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 49) true)
                  (Tree.split
                    (Tree.witness (1 / 48) false)
                    (Tree.witness (4 / 3) true)))
                (Tree.split
                  (Tree.witness (48 / 37) true)
                  (Tree.witness (3 / 64) false)))
              (Tree.witness (1 / 192) false)))
          (Tree.witness (48 / 37) true))
        (Tree.split
          (Tree.witness (1 / 32) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (48 / 35) true)
                  (Tree.witness (3 / 64) false))
                (Tree.witness (16 / 5) false))
              (Tree.witness (1 / 192) false))
            (Tree.split
              (Tree.witness (32 / 25) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (121 / 192) false)
                  (Tree.witness (1 / 96) false))
                (Tree.witness (1 / 32) false))))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (1 / 48) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 151) true)
                  (Tree.witness (7 / 192) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (1 / 64) false)
                    (Tree.witness (96 / 31) false))
                  (Tree.witness (1 / 32) false)))
              (Tree.witness (-1 / 64) false)))
          (Tree.witness (24 / 19) true))
        (Tree.split
          (Tree.witness (1 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 19) false)
              (Tree.witness (-1 / 96) false))
            (Tree.split
              (Tree.witness (192 / 61) false)
              (Tree.witness (1 / 96) false))))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-71 / 192) true)
          (Tree.split
            (Tree.witness (0) false)
            (Tree.witness (115 / 192) false)))
        (Tree.witness (-1 / 48) false))
      (Tree.witness (0) false)))

private theorem cover1RLLLRRLRL : Exterior true true false (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1)⟩ : Box) :=
  check_sound true true false (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 cover1RLLLRRLRLTree (by decide +kernel)

private def cover1RLLLRRLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-91 / 192) true)
              (Tree.witness (192 / 149) true))
            (Tree.split
              (Tree.witness (-17 / 32) true)
              (Tree.split
                (Tree.witness (48 / 37) true)
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 51) true)
                (Tree.split
                  (Tree.witness (-113 / 192) true)
                  (Tree.split
                    (Tree.witness (-17 / 32) true)
                    (Tree.witness (-64 / 27) true))))
              (Tree.witness (192 / 149) true))
            (Tree.split
              (Tree.split
                (Tree.witness (7 / 192) false)
                (Tree.witness (-107 / 192) true))
              (Tree.split
                (Tree.witness (192 / 149) true)
                (Tree.witness (-37 / 64) true)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-15 / 32) true)
              (Tree.witness (115 / 192) false))
            (Tree.split
              (Tree.witness (-1 / 2) true)
              (Tree.split
                (Tree.witness (1 / 192) false)
                (Tree.witness (-25 / 48) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 64) false)
              (Tree.witness (192 / 157) true))
            (Tree.split
              (Tree.witness (-7 / 16) true)
              (Tree.witness (48 / 41) true)))))
      (Tree.split
        (Tree.witness (-7 / 12) true)
        (Tree.split
          (Tree.witness (-101 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1 / 2) true)
              (Tree.split
                (Tree.witness (48 / 41) true)
                (Tree.witness (-50000000 / 18699419) true)))
            (Tree.witness (-101 / 192) true)))))
    (Tree.split
      (Tree.witness (96 / 77) true)
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.witness (113 / 192) false)
            (Tree.split
              (Tree.witness (-53 / 96) true)
              (Tree.witness (55 / 96) false)))
          (Tree.witness (96 / 83) true)))))

private theorem cover1RLLLRRLRRLLL : Exterior true true false (⟨(1 / 2), (3 / 4), (-1), (-3 / 4), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) :=
  check_sound true true false (⟨(1 / 2), (3 / 4), (-1), (-3 / 4), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 2 cover1RLLLRRLRRLLLTree (by decide +kernel)

private def cover1RLLLRRLRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-55 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-103 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (0) false))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (-113 / 192) true)))
        (Tree.witness (1 / 48) false))
      (Tree.witness (-109 / 192) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 151) true)
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.split
            (Tree.witness (192 / 151) true)
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 53) true)
            (Tree.split
              (Tree.witness (-33 / 64) true)
              (Tree.witness (192 / 157) true)))
          (Tree.split
            (Tree.witness (96 / 79) true)
            (Tree.split
              (Tree.witness (1 / 64) false)
              (Tree.witness (192 / 157) true)))))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-113 / 192) true)
              (Tree.witness (192 / 161) true))
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover1RLLLRRLRRLLR : Exterior true true false (⟨(1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) :=
  check_sound true true false (⟨(1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 2 cover1RLLLRRLRRLLRTree (by decide +kernel)


private theorem cover1RLLLRRLRRLL : Exterior true true false (⟨(1 / 2), (3 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (3 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 1 = (⟨(1 / 2), (3 / 4), (-1), (-3 / 4), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (3 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 1 = (⟨(1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(1 / 2), (3 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover1RLLLRRLRRLLL) (hr.symm ▸ cover1RLLLRRLRRLLR)

private def cover1RLLLRRLRRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 25) true)
                  (Tree.witness (-96 / 43) true))
                (Tree.witness (1 / 192) false))
              (Tree.witness (-192 / 85) true))
            (Tree.witness (192 / 151) true))
          (Tree.split
            (Tree.split
              (Tree.witness (5 / 192) false)
              (Tree.split
                (Tree.witness (-115 / 192) true)
                (Tree.witness (1 / 48) false)))
            (Tree.split
              (Tree.witness (32 / 25) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (16 / 13) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 41) true)
            (Tree.witness (64 / 51) true))
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 48) false)
              (Tree.witness (-192 / 85) true))
            (Tree.witness (8 / 3) false))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (0) false)
            (Tree.witness (96 / 79) true))
          (Tree.split
            (Tree.witness (-1 / 48) false)
            (Tree.witness (64 / 55) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-1 / 192) false)
            (Tree.witness (6 / 5) true))
          (Tree.witness (1 / 192) false))))
    (Tree.split
      (Tree.witness (-192 / 79) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (64 / 55) true)
              (Tree.witness (-50000000 / 18699419) true)))
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-53 / 96) true)
                  (Tree.witness (-50000000 / 18699419) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 169) true)
                    (Tree.witness (-17 / 32) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) true)
                      (Tree.witness (192 / 161) true))
                    (Tree.witness (-1 / 192) false))))
              (Tree.witness (-50000000 / 18699419) true))))
        (Tree.witness (-50000000 / 18699419) true))))

private theorem cover1RLLLRRLRRLRLL : Exterior true true false (⟨(3 / 4), (1), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) :=
  check_sound true true false (⟨(3 / 4), (1), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 3 cover1RLLLRRLRRLRLLTree (by decide +kernel)

private def cover1RLLLRRLRRLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (16 / 13) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 25) true)
              (Tree.witness (-50000000 / 18699419) true))
            (Tree.witness (192 / 151) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 41) true)
            (Tree.witness (192 / 71) false))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (-21 / 32) true))))
      (Tree.split
        (Tree.witness (96 / 83) true)
        (Tree.split
          (Tree.witness (192 / 163) true)
          (Tree.split
            (Tree.split
              (Tree.witness (6 / 5) true)
              (Tree.witness (-50000000 / 18699419) true))
            (Tree.witness (64 / 53) true))))))

private theorem cover1RLLLRRLRRLRLR : Exterior true true false (⟨(3 / 4), (1), (-1), (-3 / 4), (-1 / 4), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) :=
  check_sound true true false (⟨(3 / 4), (1), (-1), (-3 / 4), (-1 / 4), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 3 cover1RLLLRRLRRLRLRTree (by decide +kernel)


private theorem cover1RLLLRRLRRLRL : Exterior true true false (⟨(3 / 4), (1), (-1), (-3 / 4), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(3 / 4), (1), (-1), (-3 / 4), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 2 = (⟨(3 / 4), (1), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(3 / 4), (1), (-1), (-3 / 4), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 2 = (⟨(3 / 4), (1), (-1), (-3 / 4), (-1 / 4), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(3 / 4), (1), (-1), (-3 / 4), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover1RLLLRRLRRLRLL) (hr.symm ▸ cover1RLLLRRLRRLRLR)

private def cover1RLLLRRLRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (0) false)
                (Tree.witness (-109 / 192) true))
              (Tree.split
                (Tree.witness (96 / 35) false)
                (Tree.witness (-115 / 192) true)))
            (Tree.witness (-35 / 64) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1 / 192) false)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1 / 96) false)))
              (Tree.witness (96 / 35) false))
            (Tree.witness (192 / 77) false)))
        (Tree.witness (-1 / 64) false))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (-103 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-37 / 64) true)
                    (Tree.witness (-50000000 / 18699419) true))
                  (Tree.witness (-5 / 192) false))
                (Tree.witness (-50000000 / 18699419) true)))
            (Tree.witness (-53 / 96) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (48 / 17) false)
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 53) true)
            (Tree.split
              (Tree.witness (-1 / 96) false)
              (Tree.witness (8 / 3) false)))
          (Tree.split
            (Tree.witness (192 / 161) true)
            (Tree.witness (64 / 25) false))))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 41) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (32 / 27) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (32 / 13) false)
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 83) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-64 / 23) true))))
              (Tree.witness (192 / 163) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1 / 48) false))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (192 / 79) false)))))))

private theorem cover1RLLLRRLRRLRR : Exterior true true false (⟨(3 / 4), (1), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) :=
  check_sound true true false (⟨(3 / 4), (1), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 2 cover1RLLLRRLRRLRRTree (by decide +kernel)


private theorem cover1RLLLRRLRRLR : Exterior true true false (⟨(3 / 4), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(3 / 4), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 1 = (⟨(3 / 4), (1), (-1), (-3 / 4), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(3 / 4), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 1 = (⟨(3 / 4), (1), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(3 / 4), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover1RLLLRRLRRLRL) (hr.symm ▸ cover1RLLLRRLRRLRR)


private theorem cover1RLLLRRLRRL : Exterior true true false (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 0 = (⟨(1 / 2), (3 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 0 = (⟨(3 / 4), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover1RLLLRRLRRLL) (hr.symm ▸ cover1RLLLRRLRRLR)

private def cover1RLLLRRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-11 / 24) true)
            (Tree.witness (-1 / 48) false))
          (Tree.witness (-15 / 32) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-33 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-97 / 192) true)
                (Tree.split
                  (Tree.witness (109 / 192) false)
                  (Tree.witness (-97 / 192) true)))
              (Tree.witness (-33 / 64) true)))
          (Tree.witness (-1 / 2) true)))
      (Tree.split
        (Tree.witness (55 / 96) false)
        (Tree.split
          (Tree.split
            (Tree.witness (103 / 192) false)
            (Tree.witness (192 / 175) true))
          (Tree.witness (25 / 48) false))))
    (Tree.split
      (Tree.witness (-91 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (19 / 32) false)
            (Tree.split
              (Tree.witness (115 / 192) false)
              (Tree.witness (-5 / 192) false)))
          (Tree.witness (-27 / 64) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (55 / 96) false)
              (Tree.witness (-7 / 12) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-101 / 192) true)
                (Tree.witness (107 / 192) false))
              (Tree.split
                (Tree.witness (-37 / 64) true)
                (Tree.witness (192 / 175) true))))
          (Tree.split
            (Tree.witness (-101 / 192) true)
            (Tree.split
              (Tree.witness (35 / 64) false)
              (Tree.witness (-17 / 32) true)))))))

private theorem cover1RLLLRRLRRRL : Exterior true true false (⟨(1 / 2), (3 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) :=
  check_sound true true false (⟨(1 / 2), (3 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 1 cover1RLLLRRLRRRLTree (by decide +kernel)

private def cover1RLLLRRLRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1 / 32) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-5 / 192) false)
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 57) true)
                  (Tree.witness (-1 / 32) false))
                (Tree.witness (-96 / 35) true)))
            (Tree.split
              (Tree.witness (-1 / 2) true)
              (Tree.split
                (Tree.witness (-5 / 192) false)
                (Tree.split
                  (Tree.witness (-192 / 71) true)
                  (Tree.witness (-49 / 96) true)))))
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (-1 / 24) false))
                (Tree.witness (-50000000 / 18699419) true)))
            (Tree.split
              (Tree.witness (-1 / 48) false)
              (Tree.split
                (Tree.witness (-7 / 192) false)
                (Tree.witness (-50000000 / 18699419) true)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-95 / 192) true)
              (Tree.split
                (Tree.witness (-91 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-97 / 192) true)
                    (Tree.split
                      (Tree.witness (13 / 24) false)
                      (Tree.witness (-97 / 192) true)))
                  (Tree.witness (-97 / 192) true))))
            (Tree.witness (-1 / 2) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-5 / 96) false)
              (Tree.split
                (Tree.witness (-1 / 16) false)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (-3 / 64) false))))
            (Tree.witness (-5 / 96) false)))))
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 163) true)
        (Tree.split
          (Tree.witness (109 / 192) false)
          (Tree.split
            (Tree.witness (9 / 16) false)
            (Tree.witness (-3 / 64) false))))
      (Tree.split
        (Tree.witness (32 / 29) true)
        (Tree.split
          (Tree.witness (13 / 24) false)
          (Tree.split
            (Tree.witness (103 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-11 / 192) false)
                (Tree.split
                  (Tree.witness (96 / 89) true)
                  (Tree.split
                    (Tree.witness (17 / 32) false)
                    (Tree.split
                      (Tree.witness (101 / 192) false)
                      (Tree.witness (-1 / 16) false)))))
              (Tree.witness (17 / 32) false)))))))

private theorem cover1RLLLRRLRRRRL : Exterior true true false (⟨(3 / 4), (1), (-1), (-3 / 4), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) :=
  check_sound true true false (⟨(3 / 4), (1), (-1), (-3 / 4), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 2 cover1RLLLRRLRRRRLTree (by decide +kernel)

private def cover1RLLLRRLRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1 / 16) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-25 / 48) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1 / 2) true)
              (Tree.split
                (Tree.witness (-5 / 96) false)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (-25 / 48) true))))
            (Tree.witness (-101 / 192) true)))
        (Tree.witness (-1 / 2) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-3 / 64) false)
              (Tree.witness (19 / 32) false))
            (Tree.witness (-7 / 192) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-5 / 96) false)
              (Tree.witness (6 / 5) true))
            (Tree.witness (-3 / 64) false)))
        (Tree.witness (-11 / 192) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 173) true)
                (Tree.split
                  (Tree.witness (-107 / 192) true)
                  (Tree.witness (-103 / 192) true)))
              (Tree.witness (192 / 167) true))
            (Tree.split
              (Tree.witness (-103 / 192) true)
              (Tree.witness (192 / 173) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-5 / 192) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 173) true)
                      (Tree.witness (-113 / 192) true))
                    (Tree.split
                      (Tree.witness (32 / 29) true)
                      (Tree.split
                        (Tree.witness (-107 / 192) true)
                        (Tree.witness (96 / 85) true))))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (64 / 59) true)
                      (Tree.witness (-35 / 64) true))
                    (Tree.split
                      (Tree.witness (192 / 179) true)
                      (Tree.witness (-7 / 192) false)))))
              (Tree.witness (8 / 7) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-11 / 192) false)
                (Tree.witness (-107 / 192) true))
              (Tree.witness (32 / 29) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-95 / 192) true)
              (Tree.witness (103 / 192) false))
            (Tree.split
              (Tree.witness (-13 / 24) true)
              (Tree.witness (192 / 181) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-3 / 64) false)
              (Tree.witness (192 / 173) true))
            (Tree.split
              (Tree.witness (-95 / 192) true)
              (Tree.witness (192 / 181) true)))))))

private theorem cover1RLLLRRLRRRRR : Exterior true true false (⟨(3 / 4), (1), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) :=
  check_sound true true false (⟨(3 / 4), (1), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 2 cover1RLLLRRLRRRRRTree (by decide +kernel)


private theorem cover1RLLLRRLRRRR : Exterior true true false (⟨(3 / 4), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(3 / 4), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 1 = (⟨(3 / 4), (1), (-1), (-3 / 4), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(3 / 4), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 1 = (⟨(3 / 4), (1), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(3 / 4), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 1 (hl.symm ▸ cover1RLLLRRLRRRRL) (hr.symm ▸ cover1RLLLRRLRRRRR)


private theorem cover1RLLLRRLRRR : Exterior true true false (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 0 = (⟨(1 / 2), (3 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 0 = (⟨(3 / 4), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 0 (hl.symm ▸ cover1RLLLRRLRRRL) (hr.symm ▸ cover1RLLLRRLRRRR)


private theorem cover1RLLLRRLRR : Exterior true true false (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1)⟩ : Box) 4 = (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1)⟩ : Box) 4 = (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover1RLLLRRLRRL) (hr.symm ▸ cover1RLLLRRLRRR)


private theorem cover1RLLLRRLR : Exterior true true false (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover1RLLLRRLRL) (hr.symm ▸ cover1RLLLRRLRR)


private theorem cover1RLLLRRL : Exterior true true false (⟨(1 / 2), (1), (-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(1 / 2), (1), (-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover1RLLLRRLL) (hr.symm ▸ cover1RLLLRRLR)

private def cover1RLLLRRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-1 / 32) false)
    (Tree.split
      (Tree.split
        (Tree.witness (-49 / 96) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-11 / 24) true)
            (Tree.split
              (Tree.witness (-1 / 32) false)
              (Tree.witness (-53 / 96) true)))
          (Tree.witness (-1 / 48) false)))
      (Tree.witness (-31 / 64) true)))

private theorem cover1RLLLRRRL : Exterior true true false (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true true false (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 cover1RLLLRRRLTree (by decide +kernel)

private def cover1RLLLRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1 / 96) false)
          (Tree.split
            (Tree.witness (5 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-61 / 96) true)
                (Tree.witness (96 / 35) false))
              (Tree.witness (-1 / 64) false))))
        (Tree.witness (1 / 48) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-5 / 192) false)
          (Tree.split
            (Tree.witness (1 / 192) false)
            (Tree.split
              (Tree.witness (32 / 11) false)
              (Tree.witness (-7 / 192) false))))
        (Tree.witness (-1 / 64) false)))
    (Tree.witness (-3 / 64) false))

private theorem cover1RLLLRRRRL : Exterior true true false (⟨(1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (0), (1)⟩ : Box) :=
  check_sound true true false (⟨(1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 cover1RLLLRRRRLTree (by decide +kernel)

private def cover1RLLLRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-53 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-19 / 32) true)
                    (Tree.split
                      (Tree.witness (1 / 96) false)
                      (Tree.witness (-60607241 / 100000000) true)))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-33 / 64) true)
                    (Tree.witness (32 / 13) false))
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (1 / 64) false)
            (Tree.witness (-19 / 32) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-7 / 192) false)
                    (Tree.witness (192 / 73) false))
                  (Tree.witness (-1 / 32) false))
                (Tree.witness (192 / 77) false)))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.witness (-107 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-11 / 192) false))
            (Tree.witness (-60607241 / 100000000) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-17 / 32) true)
          (Tree.split
            (Tree.witness (-7 / 192) false)
            (Tree.witness (-7 / 12) true)))
        (Tree.split
          (Tree.witness (-109 / 192) true)
          (Tree.split
            (Tree.witness (-7 / 96) false)
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (-13 / 192) false)
          (Tree.split
            (Tree.witness (-1 / 16) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-35 / 64) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-53 / 96) true)
                    (Tree.split
                      (Tree.witness (-5 / 96) false)
                      (Tree.witness (-60607241 / 100000000) true)))
                  (Tree.witness (-7 / 12) true)))
              (Tree.witness (-13 / 192) false))))
        (Tree.witness (-7 / 96) false))))

private theorem cover1RLLLRRRRR : Exterior true true false (⟨(1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (0), (1)⟩ : Box) :=
  check_sound true true false (⟨(1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (0), (1)⟩ : Box) 4 cover1RLLLRRRRRTree (by decide +kernel)


private theorem cover1RLLLRRRR : Exterior true true false (⟨(1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover1RLLLRRRRL) (hr.symm ▸ cover1RLLLRRRRR)


private theorem cover1RLLLRRR : Exterior true true false (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover1RLLLRRRL) (hr.symm ▸ cover1RLLLRRRR)


private theorem cover1RLLLRR : Exterior true true false (⟨(1 / 2), (1), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(1 / 2), (1), (-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(1 / 2), (1), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover1RLLLRRL) (hr.symm ▸ cover1RLLLRRR)


private theorem cover1RLLLR : Exterior true true false (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(0), (1 / 2), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(1 / 2), (1), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover1RLLLRL) (hr.symm ▸ cover1RLLLRR)


private theorem cover1RLLL : Exterior true true false (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover1RLLLL) (hr.symm ▸ cover1RLLLR)

public theorem cover1RLLL_checked : Exterior true true false (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) := cover1RLLL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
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
        (Tree.witness (-192 / 71) true)
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRLTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRL_checked : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRRTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRR_checked : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRR
private def cover5LLRRRRRRRLRLLLRLRLLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.witness (25000000 / 5300587) true))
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
                        (Tree.split
                          (Tree.witness (25000000 / 5300587) true)
                          (Tree.split
                            (Tree.split
                              (Tree.witness (25000000 / 5300587) true)
                              (Tree.witness (-50000000 / 38852541) false))
                            (Tree.witness (25000000 / 5300587) true)))))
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
                        (Tree.witness (-50000000 / 38852541) false)
                        (Tree.witness (25000000 / 5300587) true))))
                  (Tree.witness (25000000 / 5300587) true))))))
        (Tree.witness (25000000 / 5300587) true)))
    (Tree.witness (25000000 / 5300587) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLLLLL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (3 / 8)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (-50000000 / 38852541) false))
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.witness (-50000000 / 38852541) false))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLLLLRLL : Exterior false true false (⟨(-1 / 4), (-7 / 32), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-7 / 32), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLLLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLLLLRLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-50000000 / 38852541) false)))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-50000000 / 38852541) false)))
                  (Tree.witness (25000000 / 5300587) true))))))
        (Tree.witness (25000000 / 5300587) true)))
    (Tree.witness (25000000 / 5300587) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLLLLRLRLLL : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (5 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLLLLRLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLLLLRLRLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true)))))
      (Tree.witness (-50000000 / 38852541) false))
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.witness (-50000000 / 38852541) false)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLLLLRLRLLRLL : Exterior false true false (⟨(-7 / 32), (-13 / 64), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-13 / 64), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLLLLRLRLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLLLLRLRLLRLRLLLTree : Tree :=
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
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (15679283 / 100000000) false))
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
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.witness (25000000 / 5300587) true))))))
        (Tree.witness (25000000 / 5300587) true)))
    (Tree.witness (25000000 / 5300587) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLLLLRLRLLRLRLLL : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-3 / 8), (-23 / 64), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-13 / 64), (-3 / 16), (-3 / 8), (-23 / 64), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (1 / 4), (9 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLLLLRLRLLRLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLLLLRLRLLRLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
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
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (25000000 / 5300587) true)))))
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-50000000 / 38852541) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (-48 / 37) false)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-50000000 / 38852541) false)))))
            (Tree.witness (-192 / 149) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (-48 / 37) false)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-49 / 192) true)))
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
                    (Tree.witness (-50000000 / 38852541) false)))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-25 / 96) true)
                    (Tree.witness (-48 / 37) false))))
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLLLLRLRLLRLRLLR : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-3 / 8), (-23 / 64), (1 / 2), (33 / 64), (39 / 64), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-13 / 64), (-3 / 16), (-3 / 8), (-23 / 64), (1 / 2), (33 / 64), (39 / 64), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLLLLRLRLLRLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLLLLRLRLLRLRLL : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-3 / 8), (-23 / 64), (1 / 2), (33 / 64), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-13 / 64), (-3 / 16), (-3 / 8), (-23 / 64), (1 / 2), (33 / 64), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 3 = (⟨(-13 / 64), (-3 / 16), (-3 / 8), (-23 / 64), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-13 / 64), (-3 / 16), (-3 / 8), (-23 / 64), (1 / 2), (33 / 64), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 3 = (⟨(-13 / 64), (-3 / 16), (-3 / 8), (-23 / 64), (1 / 2), (33 / 64), (39 / 64), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-13 / 64), (-3 / 16), (-3 / 8), (-23 / 64), (1 / 2), (33 / 64), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLLLLRLRLLRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLLLLRLRLLRLRLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLLLLRLRLLRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.witness (-48 / 37) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (-48 / 37) false)
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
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
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-50000000 / 38852541) false))
                    (Tree.witness (25000000 / 5300587) true)))))
            (Tree.witness (-50000000 / 38852541) false))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLLLLRLRLLRLRLR : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-13 / 64), (-3 / 16), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLLLLRLRLLRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLLLLRLRLLRLRL : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-3 / 8), (-23 / 64), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-13 / 64), (-3 / 16), (-3 / 8), (-23 / 64), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 2 = (⟨(-13 / 64), (-3 / 16), (-3 / 8), (-23 / 64), (1 / 2), (33 / 64), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-13 / 64), (-3 / 16), (-3 / 8), (-23 / 64), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 2 = (⟨(-13 / 64), (-3 / 16), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-13 / 64), (-3 / 16), (-3 / 8), (-23 / 64), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLLLLRLRLLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLLLLRLRLLRLRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLLLLRLRLLRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (25000000 / 5300587) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLLLLRLRLLRLRR : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-23 / 64), (-11 / 32), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-13 / 64), (-3 / 16), (-23 / 64), (-11 / 32), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLLLLRLRLLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLLLLRLRLLRLR : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-13 / 64), (-3 / 16), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 1 = (⟨(-13 / 64), (-3 / 16), (-3 / 8), (-23 / 64), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-13 / 64), (-3 / 16), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 1 = (⟨(-13 / 64), (-3 / 16), (-23 / 64), (-11 / 32), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-13 / 64), (-3 / 16), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLLLLRLRLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLLLLRLRLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLLLLRLRLLRL : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 0 = (⟨(-7 / 32), (-13 / 64), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 0 = (⟨(-13 / 64), (-3 / 16), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLLLLRLRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLLLLRLRLLRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLLLLRLRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-17 / 64) true)
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (192 / 41) true))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (-48 / 37) false)
                      (Tree.witness (-1638027 / 6250000) true))))))
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLLLLRLRLLRR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLLLLRLRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLLLLRLRLLR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 4 = (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 4 = (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLLLLRLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLLLLRLRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLLLLRLRLL : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 3 = (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 3 = (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLLLLRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLLLLRLRLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLLLLRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-192 / 149) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (-50000000 / 18699419) true))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-13 / 48) true)
                      (Tree.witness (-50000000 / 38852541) false))
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-55 / 192) true))
              (Tree.witness (-48 / 37) false)))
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
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.witness (-50000000 / 38852541) false)))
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
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.witness (-48 / 37) false))
                      (Tree.witness (-50000000 / 38852541) false))))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.witness (192 / 41) true)))
            (Tree.witness (-48 / 37) false))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLLLLRLRLR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLLLLRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLLLLRLRL : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-11 / 32), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-11 / 32), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 2 = (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-11 / 32), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 2 = (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-11 / 32), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLLLLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLLLLRLRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLLLLRLRRTree : Tree :=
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
        (Tree.witness (-48 / 37) false)
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-64 / 49) false))
            (Tree.witness (25000000 / 5300587) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLLLLRLRR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-11 / 32), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-3 / 16), (-11 / 32), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLLLLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLLLLRLR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 1 = (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-11 / 32), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 1 = (⟨(-7 / 32), (-3 / 16), (-11 / 32), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLLLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLLLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLLLLRL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 0 = (⟨(-1 / 4), (-7 / 32), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 0 = (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLLLLRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
      (Tree.witness (-9 / 32) true)
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLLLLRR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLLLLR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 4 = (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 4 = (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLLLL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 3 = (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 3 = (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLLLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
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
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.split
                        (Tree.witness (-50000000 / 38852541) false)
                        (Tree.witness (25000000 / 5300587) true)))
                    (Tree.witness (-50000000 / 18699419) true))
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (-50000000 / 38852541) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (-192 / 71) true))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-31 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-5 / 16) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (-61 / 192) true)
                  (Tree.witness (192 / 41) true)))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-50000000 / 38852541) false))))
              (Tree.witness (-71 / 192) true))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (-11 / 32) true))))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (25000000 / 5300587) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLLLRL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (1 / 2), (9 / 16), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (1 / 2), (9 / 16), (1 / 4), (3 / 8)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLLLRRTree : Tree :=
  (Tree.split
    (Tree.witness (-50000000 / 38852541) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-96 / 35) true))
          (Tree.witness (-50000000 / 18699419) true))
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.witness (-50000000 / 38852541) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.split
                  (Tree.witness (-19 / 64) true)
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.witness (-192 / 149) false))))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (-55 / 192) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-50000000 / 38852541) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (-64 / 49) false))
                    (Tree.witness (-50000000 / 38852541) false))))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-64 / 23) true))
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (32 / 7) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.split
                  (Tree.witness (-59 / 192) true)
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.witness (-96 / 73) false))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLLLRR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (9 / 16), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (9 / 16), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLLLR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 3 = (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (1 / 2), (9 / 16), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 3 = (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (9 / 16), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLLL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 2 = (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 2 = (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLLRTree : Tree :=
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
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-48 / 37) false))
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.witness (32 / 7) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLLR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-5 / 16), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-5 / 16), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 1 = (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 1 = (⟨(-1 / 4), (-3 / 16), (-5 / 16), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLLR)

public theorem cover5LLRRRRRRRLRLLLRLRLLLL_checked : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLLLL
private def cover6LLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (16 / 11) false)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (32 / 23) false)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (48 / 35) false)))))
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 19) true)
            (Tree.witness (32 / 23) false))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-192 / 43) true)
              (Tree.witness (-37 / 96) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (96 / 61) false)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 127) false)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (32 / 21) false)))
            (Tree.witness (192 / 133) false)))
        (Tree.split
          (Tree.witness (96 / 65) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-19 / 64) true)
                (Tree.witness (24 / 17) false))
              (Tree.split
                (Tree.witness (-11 / 32) true)
                (Tree.split
                  (Tree.witness (48 / 35) false)
                  (Tree.split
                    (Tree.witness (96 / 65) false)
                    (Tree.witness (-21 / 64) true)))))
            (Tree.witness (96 / 73) false)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (24 / 17) false)
              (Tree.witness (-71 / 192) true)))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (-17 / 48) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 41) false)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (48 / 31) false)))
            (Tree.witness (192 / 133) false))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (192 / 145) false)
              (Tree.split
                (Tree.witness (-73 / 192) true)
                (Tree.split
                  (Tree.witness (24 / 17) false)
                  (Tree.witness (-19 / 48) true))))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-71 / 192) true)
                (Tree.witness (192 / 131) false))
              (Tree.split
                (Tree.witness (-19 / 48) true)
                (Tree.split
                  (Tree.witness (-17 / 48) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (96 / 65) false)
                        (Tree.witness (-25 / 64) true))
                      (Tree.witness (-83 / 192) true))
                    (Tree.witness (-11 / 32) true)))))
            (Tree.witness (-19 / 48) true))
          (Tree.split
            (Tree.witness (-61 / 192) true)
            (Tree.witness (-19 / 48) true))))))

private theorem cover6LLRLL : Exterior false false true (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false false true (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 0 cover6LLRLLTree (by decide +kernel)

private def cover6LLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (48 / 41) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (55 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (47 / 192) false)
                  (Tree.witness (16 / 13) false))
                (Tree.witness (96 / 79) false))
              (Tree.split
                (Tree.witness (11 / 48) false)
                (Tree.split
                  (Tree.witness (37 / 192) false)
                  (Tree.split
                    (Tree.witness (7 / 32) false)
                    (Tree.witness (-27 / 64) true)))))
            (Tree.witness (3 / 16) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 77) false)
              (Tree.witness (-15 / 32) true))
            (Tree.witness (17 / 64) false))
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 27) false)
              (Tree.witness (-7 / 16) true))
            (Tree.witness (64 / 59) false))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (4 / 3) false)
            (Tree.split
              (Tree.witness (64 / 49) false)
              (Tree.witness (11 / 48) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 149) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (5 / 24) false)
                  (Tree.witness (-41 / 96) true))
                (Tree.witness (192 / 149) false)))
            (Tree.split
              (Tree.witness (192 / 163) false)
              (Tree.witness (37 / 192) false))))
        (Tree.split
          (Tree.split
            (Tree.witness (-23 / 48) true)
            (Tree.split
              (Tree.witness (192 / 155) false)
              (Tree.witness (-55 / 96) true)))
          (Tree.witness (8 / 7) false)))))

private theorem cover6LLRLR : Exterior false false true (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false false true (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 0 cover6LLRLRTree (by decide +kernel)


private theorem cover6LLRL : Exterior false false true (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover6LLRLL) (hr.symm ▸ cover6LLRLR)

private def cover6LLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (16 / 11) false))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (-67 / 192) true)))
    (Tree.witness (-17 / 48) true))

private theorem cover6LLRRL : Exterior false false true (⟨(-1), (0), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false false true (⟨(-1), (0), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 cover6LLRRLTree (by decide +kernel)

private def cover6LLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 151) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (192 / 157) false)))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-23 / 96) true)
                (Tree.witness (181 / 192) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (47 / 48) false)
                  (Tree.witness (-49 / 192) true))
                (Tree.witness (15 / 16) false)))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-15 / 64) true)
                (Tree.witness (23 / 24) false)))))
        (Tree.witness (-19 / 64) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 29) false)
            (Tree.witness (-37 / 96) true))
          (Tree.witness (29 / 32) false))
        (Tree.witness (-37 / 96) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 77) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 25) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (16 / 13) false))
              (Tree.witness (192 / 149) false)))
          (Tree.witness (192 / 181) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-25 / 64) true)
              (Tree.witness (96 / 77) false))
            (Tree.witness (-37 / 96) true))
          (Tree.split
            (Tree.witness (-64 / 3) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-24) true)
                (Tree.witness (-79 / 192) true))
              (Tree.witness (-24) true)))))
      (Tree.split
        (Tree.witness (192 / 167) false)
        (Tree.split
          (Tree.witness (-89 / 192) true)
          (Tree.witness (47 / 48) false)))))

private theorem cover6LLRRRL : Exterior false false true (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false false true (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 cover6LLRRRLTree (by decide +kernel)

private def cover6LLRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (37 / 192) false)))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-83 / 192) true)
        (Tree.split
          (Tree.witness (61 / 64) false)
          (Tree.witness (-71 / 192) true)))
      (Tree.witness (-11 / 24) true)))

private theorem cover6LLRRRRL : Exterior false false true (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false false true (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 cover6LLRRRRLTree (by decide +kernel)

private def cover6LLRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (48 / 41) false))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-41 / 96) true))
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 25) false)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (64 / 55) false)))
              (Tree.witness (192 / 155) false)))
          (Tree.split
            (Tree.witness (-71 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-25 / 64) true)
                  (Tree.split
                    (Tree.witness (16 / 13) false)
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (16 / 13) false))))
                (Tree.witness (-41 / 96) true))
              (Tree.witness (-11 / 24) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (11 / 64) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (96 / 89) false))
            (Tree.witness (16 / 15) false))
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-43 / 96) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (31 / 192) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-11 / 32) true)
                      (Tree.witness (48 / 43) false))
                    (Tree.witness (11 / 64) false))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.split
                (Tree.witness (47 / 48) false)
                (Tree.split
                  (Tree.witness (-23 / 48) true)
                  (Tree.witness (191 / 192) false)))))))
      (Tree.split
        (Tree.witness (-85 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-32) true)
              (Tree.witness (-7 / 16) true)))
          (Tree.split
            (Tree.witness (-7 / 16) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-11 / 24) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-41 / 96) true)
                      (Tree.split
                        (Tree.witness (-32) true)
                        (Tree.witness (-11 / 24) true)))
                    (Tree.witness (1 / 6) false)))
                (Tree.witness (-31 / 64) true))
              (Tree.witness (-97 / 192) true))))))
    (Tree.split
      (Tree.split
        (Tree.witness (-89 / 192) true)
        (Tree.split
          (Tree.witness (89 / 96) false)
          (Tree.split
            (Tree.witness (-91 / 192) true)
            (Tree.witness (-49 / 96) true))))
      (Tree.witness (-95 / 192) true)))

private theorem cover6LLRRRRR : Exterior false false true (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false false true (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 cover6LLRRRRRTree (by decide +kernel)


private theorem cover6LLRRRR : Exterior false false true (⟨(-1 / 2), (0), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(-1 / 2), (0), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover6LLRRRRL) (hr.symm ▸ cover6LLRRRRR)


private theorem cover6LLRRR : Exterior false false true (⟨(-1), (0), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(-1 / 2), (0), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(-1), (0), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover6LLRRRL) (hr.symm ▸ cover6LLRRRR)


private theorem cover6LLRR : Exterior false false true (⟨(-1), (0), (-1), (0), (0), (1), (0), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (0), (1), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (0), (1), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(-1), (0), (-1), (0), (0), (1), (0), (1), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover6LLRRL) (hr.symm ▸ cover6LLRRR)


private theorem cover6LLR : Exterior false false true (⟨(-1), (0), (-1), (0), (0), (1), (-1), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (0), (1), (-1), (1), (-1), (1)⟩ : Box) 3 = (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0), (-1), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (0), (1), (-1), (1), (-1), (1)⟩ : Box) 3 = (⟨(-1), (0), (-1), (0), (0), (1), (0), (1), (-1), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(-1), (0), (-1), (0), (0), (1), (-1), (1), (-1), (1)⟩ : Box) 3 (hl.symm ▸ cover6LLRL) (hr.symm ▸ cover6LLRR)

public theorem cover6LLR_checked : Exterior false false true (⟨(-1), (0), (-1), (0), (0), (1), (-1), (1), (-1), (1)⟩ : Box) := cover6LLR

end CFM.Six.PhaseCover
