module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover4RLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-5 / 12) true)
      (Tree.split
        (Tree.witness (-17 / 48) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-73 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-41 / 96) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-27 / 64) true)
                      (Tree.witness (64 / 35) false))
                    (Tree.witness (-89 / 192) true)))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-27 / 64) true)
                      (Tree.witness (24 / 13) false))
                    (Tree.witness (-29 / 64) true))
                  (Tree.witness (-7 / 192) false)))
              (Tree.witness (-29 / 64) true)))
          (Tree.witness (-7 / 16) true))))
    (Tree.split
      (Tree.witness (-29 / 64) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-85 / 192) true)
              (Tree.witness (-48 / 31) true))
            (Tree.split
              (Tree.witness (-23 / 48) true)
              (Tree.witness (-192 / 119) true)))
          (Tree.witness (-95 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-91 / 192) true)
              (Tree.split
                (Tree.witness (-31 / 64) true)
                (Tree.witness (-192 / 127) true)))
            (Tree.witness (-97 / 192) true))
          (Tree.witness (-25 / 48) true)))))

private theorem cover4RLRL : Exterior false true true (⟨(0), (1), (-1), (0), (0), (1), (-1), (0), (-1), (1)⟩ : Box) :=
  check_sound false true true (⟨(0), (1), (-1), (0), (0), (1), (-1), (0), (-1), (1)⟩ : Box) 4 cover4RLRLTree (by decide +kernel)

private def cover4RLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-35 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-73 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (73 / 192) false)
                        (Tree.witness (-67 / 192) true))
                      (Tree.split
                        (Tree.witness (192 / 109) false)
                        (Tree.witness (-23 / 64) true))))
                  (Tree.witness (-11 / 32) true)))
              (Tree.witness (-73 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-77 / 192) true)
                (Tree.witness (192 / 115) false))
              (Tree.witness (-13 / 32) true))))
        (Tree.witness (-19 / 48) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-21 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (9 / 32) false)
                        (Tree.witness (-59 / 192) true))
                      (Tree.split
                        (Tree.witness (29 / 96) false)
                        (Tree.witness (-5 / 16) true))))
                  (Tree.witness (31 / 96) false))
                (Tree.witness (1 / 4) false))
              (Tree.witness (-21 / 64) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-61 / 192) true)
                      (Tree.witness (12 / 7) false))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (64 / 37) false)
                        (Tree.witness (-59 / 192) true))
                      (Tree.witness (12 / 7) false)))
                  (Tree.witness (192 / 119) false))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-5 / 16) true)
                      (Tree.witness (8 / 5) false))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (19 / 96) false)
                        (Tree.witness (-19 / 64) true))
                      (Tree.witness (192 / 119) false)))
                  (Tree.split
                    (Tree.witness (-21 / 64) true)
                    (Tree.split
                      (Tree.witness (1 / 4) false)
                      (Tree.witness (192 / 119) false)))))
              (Tree.witness (-21 / 64) true))))
        (Tree.split
          (Tree.witness (-71 / 192) true)
          (Tree.split
            (Tree.witness (67 / 192) false)
            (Tree.split
              (Tree.witness (59 / 192) false)
              (Tree.witness (-79 / 192) true))))))
    (Tree.split
      (Tree.witness (-83 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-19 / 48) true)
          (Tree.split
            (Tree.witness (-64) false)
            (Tree.witness (-71 / 192) true)))
        (Tree.witness (-7 / 16) true))))

private theorem cover4RLRRLLL : Exterior false true true (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false true true (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 cover4RLRRLLLTree (by decide +kernel)

private def cover4RLRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-71 / 192) true)
          (Tree.witness (12 / 7) false))
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 109) false)
            (Tree.witness (-41 / 96) true))
          (Tree.witness (12 / 7) false)))
      (Tree.split
        (Tree.witness (-31 / 64) true)
        (Tree.split
          (Tree.witness (-29 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-49 / 96) true)
              (Tree.witness (48 / 29) false))
            (Tree.witness (-103 / 192) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 115) false)
            (Tree.witness (-71 / 192) true))
          (Tree.witness (48 / 29) false))
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 115) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-35 / 96) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 113) false)
                      (Tree.witness (-25 / 64) true))
                    (Tree.witness (192 / 113) false)))
                (Tree.witness (-13 / 32) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-17 / 48) true)
                    (Tree.witness (8 / 5) false))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 119) false)
                      (Tree.witness (-21 / 64) true))
                    (Tree.witness (192 / 119) false)))
                (Tree.witness (192 / 127) false))))
          (Tree.witness (64 / 39) false)))
      (Tree.split
        (Tree.witness (192 / 131) false)
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 21) false)
            (Tree.witness (-83 / 192) true))
          (Tree.witness (192 / 125) false)))))

private theorem cover4RLRRLLRL : Exterior false true true (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false true true (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 cover4RLRRLLRLTree (by decide +kernel)

private def cover4RLRRLLRRTree : Tree :=
  (Tree.split
    (Tree.witness (-97 / 192) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-83 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-91 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-73 / 192) true)
                  (Tree.split
                    (Tree.witness (-79 / 192) true)
                    (Tree.witness (192 / 121) false)))
                (Tree.witness (-89 / 192) true)))
            (Tree.witness (-29 / 64) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-41 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-77 / 192) true)
                  (Tree.split
                    (Tree.witness (-35 / 96) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (5 / 96) false)
                          (Tree.witness (-41 / 96) true))
                        (Tree.split
                          (Tree.witness (3 / 64) false)
                          (Tree.witness (-37 / 96) true)))
                      (Tree.witness (-64) false))))
                (Tree.witness (-7 / 16) true)))
            (Tree.split
              (Tree.witness (-1 / 2) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-29 / 64) true)
                  (Tree.witness (-48) false))
                (Tree.witness (-31 / 64) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 61) false)
                  (Tree.witness (96 / 61) false))
                (Tree.witness (-1 / 2) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 121) false)
                      (Tree.split
                        (Tree.witness (-23 / 48) true)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-83 / 192) true)
                            (Tree.witness (1 / 32) false))
                          (Tree.witness (-15 / 32) true))))
                    (Tree.witness (96 / 61) false))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (8 / 5) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (1 / 64) false)
                          (Tree.witness (-15 / 32) true))
                        (Tree.witness (1 / 32) false)))
                    (Tree.witness (96 / 61) false)))
                (Tree.witness (48 / 31) false)))
            (Tree.split
              (Tree.witness (-19 / 32) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-89 / 192) true)
                    (Tree.witness (-113 / 192) true))
                  (Tree.split
                    (Tree.witness (-64) false)
                    (Tree.witness (1 / 192) false)))
                (Tree.witness (-17 / 32) true))))))
      (Tree.witness (-95 / 192) true)))

private theorem cover4RLRRLLRR : Exterior false true true (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false true true (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) 3 cover4RLRRLLRRTree (by decide +kernel)


private theorem cover4RLRRLLR : Exterior false true true (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover4RLRRLLRL) (hr.symm ▸ cover4RLRRLLRR)


private theorem cover4RLRRLL : Exterior false true true (⟨(0), (1 / 2), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(0), (1 / 2), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover4RLRRLLL) (hr.symm ▸ cover4RLRRLLR)

private def cover4RLRRLRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-67 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (43 / 48) true)
                (Tree.witness (-23 / 64) true))
              (Tree.split
                (Tree.witness (85 / 96) true)
                (Tree.witness (-3 / 8) true))))
          (Tree.witness (-23 / 64) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (12 / 7) false)
                (Tree.split
                  (Tree.witness (-11 / 32) true)
                  (Tree.witness (-64 / 3) false)))
              (Tree.witness (32 / 19) false))
            (Tree.split
              (Tree.split
                (Tree.witness (55 / 64) true)
                (Tree.witness (-192 / 7) false))
              (Tree.witness (96 / 55) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (67 / 192) false)
                (Tree.witness (-17 / 48) true))
              (Tree.split
                (Tree.witness (71 / 192) false)
                (Tree.witness (-71 / 192) true)))
            (Tree.witness (167 / 192) true))))
      (Tree.split
        (Tree.witness (-19 / 48) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-11 / 32) true)
            (Tree.witness (-96 / 5) false))
          (Tree.witness (-17 / 48) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (96 / 53) false)
          (Tree.witness (-25 / 64) true))
        (Tree.witness (192 / 113) false))
      (Tree.split
        (Tree.witness (-27 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-71 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (12 / 7) false)
                (Tree.witness (-35 / 96) true))
              (Tree.witness (32 / 19) false)))
          (Tree.witness (-19 / 48) true)))))

private theorem cover4RLRRLRLLLLL : Exterior false true true (⟨(1 / 2), (3 / 4), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true true (⟨(1 / 2), (3 / 4), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 1 cover4RLRRLRLLLLLTree (by decide +kernel)

private def cover4RLRRLRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (181 / 192) true)
        (Tree.split
          (Tree.witness (64 / 37) false)
          (Tree.witness (27 / 32) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-71 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-25 / 64) true)
                  (Tree.witness (-64 / 3) false))
                (Tree.witness (-71 / 192) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-77 / 192) true)
                  (Tree.witness (96 / 53) false))
                (Tree.witness (-25 / 64) true))))
          (Tree.witness (-19 / 48) true))
        (Tree.split
          (Tree.witness (-96 / 5) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-48) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-25 / 64) true)
                  (Tree.witness (-192 / 5) false))
                (Tree.witness (-73 / 192) true)))
            (Tree.split
              (Tree.witness (-192 / 5) false)
              (Tree.split
                (Tree.witness (167 / 192) true)
                (Tree.witness (-192 / 5) false)))))))
    (Tree.split
      (Tree.witness (192 / 109) false)
      (Tree.split
        (Tree.witness (-23 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 109) false)
                (Tree.witness (-96 / 5) false))
              (Tree.witness (96 / 55) false))
            (Tree.witness (12 / 7) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 113) false)
                (Tree.witness (-77 / 192) true))
              (Tree.witness (192 / 115) false))
            (Tree.witness (64 / 39) false))))))

private theorem cover4RLRRLRLLLLR : Exterior false true true (⟨(3 / 4), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true true (⟨(3 / 4), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 1 cover4RLRRLRLLLLRTree (by decide +kernel)


private theorem cover4RLRRLRLLLL : Exterior false true true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(1 / 2), (3 / 4), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(3 / 4), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 0 (hl.symm ▸ cover4RLRRLRLLLLL) (hr.symm ▸ cover4RLRRLRLLLLR)

private def cover4RLRRLRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-5 / 12) true)
          (Tree.witness (37 / 96) false))
        (Tree.witness (-41 / 96) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-85 / 192) true)
          (Tree.witness (5 / 6) true))
        (Tree.witness (-29 / 64) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (55 / 64) true)
            (Tree.witness (-27 / 64) true))
          (Tree.witness (77 / 96) true))
        (Tree.split
          (Tree.witness (-85 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-25 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (53 / 64) true)
                  (Tree.witness (-13 / 32) true))
                (Tree.split
                  (Tree.witness (13 / 16) true)
                  (Tree.witness (-41 / 96) true))))
            (Tree.witness (-7 / 16) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (-25 / 64) true)
          (Tree.witness (151 / 192) true))
        (Tree.witness (-77 / 192) true))))

private theorem cover4RLRRLRLLLR : Exterior false true true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 cover4RLRRLRLLLRTree (by decide +kernel)


private theorem cover4RLRRLRLLL : Exterior false true true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover4RLRRLRLLLL) (hr.symm ▸ cover4RLRRLRLLLR)

private def cover4RLRRLRLLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (21 / 64) false)
              (Tree.witness (-96 / 5) false))
            (Tree.split
              (Tree.witness (32 / 19) false)
              (Tree.witness (-192 / 7) false)))
          (Tree.split
            (Tree.witness (-32) false)
            (Tree.split
              (Tree.witness (64 / 37) false)
              (Tree.witness (-64 / 3) false))))
        (Tree.split
          (Tree.split
            (Tree.witness (65 / 192) false)
            (Tree.split
              (Tree.witness (19 / 64) false)
              (Tree.split
                (Tree.witness (192 / 121) false)
                (Tree.split
                  (Tree.witness (-64) false)
                  (Tree.witness (55 / 192) false)))))
          (Tree.split
            (Tree.split
              (Tree.witness (5 / 16) false)
              (Tree.witness (-48) false))
            (Tree.witness (8 / 5) false))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-48) false)
            (Tree.split
              (Tree.witness (41 / 192) false)
              (Tree.witness (-32) false)))
          (Tree.split
            (Tree.witness (-32) false)
            (Tree.split
              (Tree.witness (23 / 96) false)
              (Tree.witness (-192 / 7) false))))
        (Tree.split
          (Tree.witness (13 / 48) false)
          (Tree.split
            (Tree.split
              (Tree.witness (23 / 96) false)
              (Tree.witness (-192 / 5) false))
            (Tree.split
              (Tree.witness (23 / 96) false)
              (Tree.witness (-64) false))))))
    (Tree.witness (-48) false))

private theorem cover4RLRRLRLLRLLL : Exterior false true true (⟨(1 / 2), (3 / 4), (-1), (-3 / 4), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true true (⟨(1 / 2), (3 / 4), (-1), (-3 / 4), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 2 cover4RLRRLRLLRLLLTree (by decide +kernel)

private def cover4RLRRLRLLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (64 / 39) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (41 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 5) false)
                  (Tree.witness (8 / 5) false))
                (Tree.witness (17 / 96) false)))
            (Tree.witness (48 / 29) false))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 113) false)
              (Tree.witness (-192 / 5) false))
            (Tree.witness (192 / 113) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (11 / 48) false)
              (Tree.split
                (Tree.witness (8 / 5) false)
                (Tree.witness (43 / 192) false)))
            (Tree.witness (96 / 59) false))
          (Tree.witness (8 / 5) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-24) false)
            (Tree.split
              (Tree.witness (48 / 29) false)
              (Tree.witness (-24) false)))
          (Tree.witness (-32) false))
        (Tree.split
          (Tree.witness (-23 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 121) false)
              (Tree.witness (-32) false))
            (Tree.witness (96 / 61) false))))
      (Tree.split
        (Tree.witness (-48) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-21 / 64) true)
            (Tree.split
              (Tree.witness (48 / 31) false)
              (Tree.witness (-71 / 192) true)))
          (Tree.split
            (Tree.witness (-48) false)
            (Tree.split
              (Tree.witness (8 / 5) false)
              (Tree.witness (-48) false)))))))

private theorem cover4RLRRLRLLRLLR : Exterior false true true (⟨(1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true true (⟨(1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 2 cover4RLRRLRLLRLLRTree (by decide +kernel)


private theorem cover4RLRRLRLLRLL : Exterior false true true (⟨(1 / 2), (3 / 4), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (3 / 4), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(1 / 2), (3 / 4), (-1), (-3 / 4), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (3 / 4), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(1 / 2), (3 / 4), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 1 (hl.symm ▸ cover4RLRRLRLLRLLL) (hr.symm ▸ cover4RLRRLRLLRLLR)

private def cover4RLRRLRLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 7) false)
              (Tree.witness (192 / 113) false))
            (Tree.witness (32 / 19) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (23 / 64) false)
                (Tree.witness (-32) false))
              (Tree.witness (157 / 192) true))
            (Tree.witness (13 / 16) true)))
        (Tree.split
          (Tree.witness (-64) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-192) false)
              (Tree.split
                (Tree.witness (7 / 24) false)
                (Tree.witness (-48) false)))
            (Tree.split
              (Tree.witness (-96) false)
              (Tree.witness (192 / 119) false)))))
      (Tree.witness (-32) false))
    (Tree.split
      (Tree.witness (64 / 39) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 7) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-64) false)
              (Tree.witness (96 / 59) false))
            (Tree.witness (192 / 121) false)))
        (Tree.witness (-192) false))))

private theorem cover4RLRRLRLLRLR : Exterior false true true (⟨(3 / 4), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true true (⟨(3 / 4), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 1 cover4RLRRLRLLRLRTree (by decide +kernel)


private theorem cover4RLRRLRLLRL : Exterior false true true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(1 / 2), (3 / 4), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(3 / 4), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 0 (hl.symm ▸ cover4RLRRLRLLRLL) (hr.symm ▸ cover4RLRRLRLLRLR)

private def cover4RLRRLRLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (5 / 16) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-25 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.witness (67 / 192) false)
                (Tree.witness (-25 / 64) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-13 / 32) true)
                  (Tree.split
                    (Tree.witness (-64) false)
                    (Tree.witness (-13 / 32) true)))
                (Tree.witness (-79 / 192) true))))
          (Tree.witness (-5 / 12) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-67 / 192) true)
            (Tree.witness (192) false))
          (Tree.witness (53 / 192) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (77 / 96) true)
        (Tree.split
          (Tree.witness (192 / 127) false)
          (Tree.witness (23 / 96) false)))
      (Tree.split
        (Tree.witness (-37 / 96) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-73 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 43) false)
                  (Tree.split
                    (Tree.witness (192) false)
                    (Tree.witness (25 / 96) false)))
                (Tree.witness (-73 / 192) true))
              (Tree.witness (96 / 65) false)))
          (Tree.witness (-25 / 64) true)))))

private theorem cover4RLRRLRLLRRL : Exterior false true true (⟨(1 / 2), (3 / 4), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true true (⟨(1 / 2), (3 / 4), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 1 cover4RLRRLRLLRRLTree (by decide +kernel)

private def cover4RLRRLRLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (149 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192) false)
              (Tree.split
                (Tree.witness (77 / 96) true)
                (Tree.witness (-192) false)))
            (Tree.split
              (Tree.witness (-192) false)
              (Tree.split
                (Tree.witness (25 / 32) true)
                (Tree.witness (-96) false))))
          (Tree.split
            (Tree.witness (11 / 32) false)
            (Tree.witness (51 / 64) true)))
        (Tree.split
          (Tree.witness (192) false)
          (Tree.split
            (Tree.witness (19 / 64) false)
            (Tree.split
              (Tree.witness (5 / 16) false)
              (Tree.witness (3 / 4) true))))))
    (Tree.split
      (Tree.witness (145 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (151 / 192) true)
                (Tree.witness (-25 / 64) true))
              (Tree.witness (48 / 31) false))
            (Tree.split
              (Tree.split
                (Tree.witness (37 / 48) true)
                (Tree.witness (48) false))
              (Tree.witness (77 / 96) true)))
          (Tree.witness (149 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (3 / 2) false)
                (Tree.witness (-192) false))
              (Tree.witness (192 / 127) false))
            (Tree.split
              (Tree.witness (48) false)
              (Tree.witness (192 / 125) false)))
          (Tree.witness (3 / 4) true)))))

private theorem cover4RLRRLRLLRRR : Exterior false true true (⟨(3 / 4), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true true (⟨(3 / 4), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 1 cover4RLRRLRLLRRRTree (by decide +kernel)


private theorem cover4RLRRLRLLRR : Exterior false true true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 0 = (⟨(1 / 2), (3 / 4), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 0 = (⟨(3 / 4), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 0 (hl.symm ▸ cover4RLRRLRLLRRL) (hr.symm ▸ cover4RLRRLRLLRRR)


private theorem cover4RLRRLRLLR : Exterior false true true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) 4 = (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) 4 = (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover4RLRRLRLLRL) (hr.symm ▸ cover4RLRRLRLLRR)


private theorem cover4RLRRLRLL : Exterior false true true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover4RLRRLRLLL) (hr.symm ▸ cover4RLRRLRLLR)

private def cover4RLRRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-43 / 96) true)
              (Tree.witness (-48) false))
            (Tree.witness (-19 / 48) true))
          (Tree.witness (-13 / 32) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-77 / 192) true)
              (Tree.witness (-192 / 7) false))
            (Tree.split
              (Tree.witness (-7 / 16) true)
              (Tree.witness (-192 / 7) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-7 / 16) true)
              (Tree.split
                (Tree.witness (-24) false)
                (Tree.witness (-77 / 192) true)))
            (Tree.split
              (Tree.witness (-23 / 48) true)
              (Tree.witness (-96) false)))))
      (Tree.witness (-85 / 192) true))
    (Tree.split
      (Tree.witness (-64) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-41 / 96) true)
              (Tree.witness (64 / 3) false))
            (Tree.witness (-79 / 192) true))
          (Tree.witness (-79 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-48) false)
                (Tree.witness (-85 / 192) true))
              (Tree.witness (64) false))
            (Tree.witness (64) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-7 / 16) true)
                  (Tree.witness (192 / 5) false))
                (Tree.witness (-31 / 64) true))
              (Tree.split
                (Tree.witness (192) false)
                (Tree.witness (-27 / 64) true)))
            (Tree.split
              (Tree.witness (-11 / 24) true)
              (Tree.witness (192 / 5) false)))))))

private theorem cover4RLRRLRLR : Exterior false true true (⟨(1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false true true (⟨(1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) 3 cover4RLRRLRLRTree (by decide +kernel)


private theorem cover4RLRRLRL : Exterior false true true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover4RLRRLRLL) (hr.symm ▸ cover4RLRRLRLR)

private def cover4RLRRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 107) false)
            (Tree.split
              (Tree.witness (-43 / 96) true)
              (Tree.witness (192 / 115) false)))
          (Tree.witness (96 / 55) false))
        (Tree.witness (192 / 113) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-15 / 32) true)
              (Tree.split
                (Tree.witness (192 / 113) false)
                (Tree.witness (-91 / 192) true)))
            (Tree.witness (-31 / 64) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-29 / 64) true)
              (Tree.witness (192 / 115) false))
            (Tree.witness (-47 / 96) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-5 / 12) true)
              (Tree.witness (25 / 32) true))
            (Tree.witness (-7 / 16) true))
          (Tree.split
            (Tree.witness (48 / 29) false)
            (Tree.split
              (Tree.witness (-1 / 2) true)
              (Tree.witness (8 / 5) false))))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 19) false)
            (Tree.split
              (Tree.witness (96 / 59) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (64 / 39) false)
                      (Tree.witness (-192 / 5) false))
                    (Tree.witness (96 / 59) false))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (32 / 19) false)
                      (Tree.witness (-32) false))
                    (Tree.witness (192 / 115) false)))
                (Tree.witness (64 / 41) false))))
          (Tree.witness (192 / 115) false))
        (Tree.witness (96 / 59) false))
      (Tree.witness (64 / 45) false)))

private theorem cover4RLRRLRRL : Exterior false true true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false true true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 cover4RLRRLRRLTree (by decide +kernel)

private def cover4RLRRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-85 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-103 / 192) true)
            (Tree.witness (48 / 29) false))
          (Tree.witness (-37 / 64) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-15 / 32) true)
            (Tree.split
              (Tree.witness (1 / 64) false)
              (Tree.witness (-85 / 192) true)))
          (Tree.witness (-5 / 192) false))
        (Tree.witness (-7 / 192) false)))
    (Tree.witness (-97 / 192) true))

private theorem cover4RLRRLRRRL : Exterior false true true (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1), (0)⟩ : Box) :=
  check_sound false true true (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1), (0)⟩ : Box) 4 cover4RLRRLRRRLTree (by decide +kernel)

private def cover4RLRRLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 7) false)
                  (Tree.split
                    (Tree.witness (192 / 119) false)
                    (Tree.witness (5 / 192) false)))
                (Tree.witness (-192 / 7) false))
              (Tree.split
                (Tree.witness (-11 / 24) true)
                (Tree.split
                  (Tree.witness (-27 / 64) true)
                  (Tree.witness (192 / 121) false))))
            (Tree.split
              (Tree.witness (-192 / 5) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-77 / 192) true)
                  (Tree.split
                    (Tree.witness (64 / 41) false)
                    (Tree.witness (-41 / 96) true)))
                (Tree.witness (-192) false))))
          (Tree.split
            (Tree.split
              (Tree.witness (-32) false)
              (Tree.witness (-31 / 64) true))
            (Tree.witness (-96) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 119) false)
            (Tree.split
              (Tree.witness (1 / 48) false)
              (Tree.witness (96 / 61) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-1 / 64) false)
              (Tree.witness (-13 / 24) true))
            (Tree.split
              (Tree.witness (-1 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-29 / 64) true)
                  (Tree.witness (192 / 131) false))
                (Tree.witness (-96) false))))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-24) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-64) false)
                  (Tree.witness (192 / 119) false))
                (Tree.witness (192 / 121) false)))
            (Tree.witness (-64) false))
          (Tree.witness (-64) false))
        (Tree.split
          (Tree.witness (192 / 119) false)
          (Tree.witness (-1 / 48) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (-85 / 192) true)
        (Tree.split
          (Tree.witness (96 / 65) false)
          (Tree.witness (-13 / 24) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-85 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (48) false)
                  (Tree.witness (32 / 21) false))
                (Tree.witness (64 / 43) false))
              (Tree.witness (-91 / 192) true)))
          (Tree.split
            (Tree.witness (-97 / 192) true)
            (Tree.split
              (Tree.witness (96) false)
              (Tree.witness (-17 / 32) true))))
        (Tree.split
          (Tree.witness (3 / 2) false)
          (Tree.split
            (Tree.witness (-35 / 64) true)
            (Tree.witness (96 / 67) false))))))

private theorem cover4RLRRLRRRR : Exterior false true true (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (-1), (0)⟩ : Box) :=
  check_sound false true true (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (-1), (0)⟩ : Box) 4 cover4RLRRLRRRRTree (by decide +kernel)


private theorem cover4RLRRLRRR : Exterior false true true (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover4RLRRLRRRL) (hr.symm ▸ cover4RLRRLRRRR)


private theorem cover4RLRRLRR : Exterior false true true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover4RLRRLRRL) (hr.symm ▸ cover4RLRRLRRR)


private theorem cover4RLRRLR : Exterior false true true (⟨(1 / 2), (1), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(1 / 2), (1), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover4RLRRLRL) (hr.symm ▸ cover4RLRRLRR)


private theorem cover4RLRRL : Exterior false true true (⟨(0), (1), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(0), (1 / 2), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(1 / 2), (1), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(0), (1), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover4RLRRLL) (hr.symm ▸ cover4RLRRLR)

private def cover4RLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-97 / 192) true)
          (Tree.witness (25 / 96) false))
        (Tree.witness (-103 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-9 / 16) true)
          (Tree.split
            (Tree.witness (-23 / 48) true)
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.witness (-113 / 192) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (59 / 192) false)
                  (Tree.witness (-101 / 192) true))
                (Tree.witness (-97 / 192) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (67 / 192) false)
                  (Tree.witness (-1 / 2) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-49 / 96) true)
                    (Tree.witness (29 / 96) false))
                  (Tree.witness (-101 / 192) true))))
            (Tree.split
              (Tree.witness (-107 / 192) true)
              (Tree.split
                (Tree.witness (-32 / 19) true)
                (Tree.witness (-109 / 192) true))))
          (Tree.witness (61 / 192) false))
        (Tree.split
          (Tree.witness (-13 / 24) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-49 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-49 / 96) true)
                    (Tree.witness (7 / 24) false))
                  (Tree.witness (-25 / 48) true))
                (Tree.witness (-49 / 96) true)))
            (Tree.witness (-55 / 96) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (-97 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (25 / 96) false)
                  (Tree.witness (-25 / 48) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-17 / 32) true)
                    (Tree.witness (65 / 96) true))
                  (Tree.witness (-107 / 192) true)))
              (Tree.split
                (Tree.witness (45 / 64) true)
                (Tree.split
                  (Tree.witness (2 / 3) true)
                  (Tree.split
                    (Tree.witness (-9 / 16) true)
                    (Tree.witness (2 / 3) true)))))
            (Tree.split
              (Tree.witness (-19 / 32) true)
              (Tree.split
                (Tree.witness (43 / 192) false)
                (Tree.witness (-60607241 / 100000000) true)))))
        (Tree.witness (-53 / 96) true))))

private theorem cover4RLRRR : Exterior false true true (⟨(0), (1), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false true true (⟨(0), (1), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 0 cover4RLRRRTree (by decide +kernel)


private theorem cover4RLRR : Exterior false true true (⟨(0), (1), (-1), (0), (0), (1), (0), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (0), (1), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (0), (1), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(0), (1), (-1), (0), (0), (1), (0), (1), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover4RLRRL) (hr.symm ▸ cover4RLRRR)


private theorem cover4RLR : Exterior false true true (⟨(0), (1), (-1), (0), (0), (1), (-1), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (0), (1), (-1), (1), (-1), (1)⟩ : Box) 3 = (⟨(0), (1), (-1), (0), (0), (1), (-1), (0), (-1), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (0), (1), (-1), (1), (-1), (1)⟩ : Box) 3 = (⟨(0), (1), (-1), (0), (0), (1), (0), (1), (-1), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(0), (1), (-1), (0), (0), (1), (-1), (1), (-1), (1)⟩ : Box) 3 (hl.symm ▸ cover4RLRL) (hr.symm ▸ cover4RLRR)

public theorem cover4RLR_checked : Exterior false true true (⟨(0), (1), (-1), (0), (0), (1), (-1), (1), (-1), (1)⟩ : Box) := cover4RLR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.witness (-60607241 / 100000000) true))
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
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (192 / 41) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.split
                        (Tree.witness (-50000000 / 38852541) false)
                        (Tree.split
                          (Tree.witness (-192 / 149) false)
                          (Tree.witness (-60607241 / 100000000) true))))
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.witness (-60607241 / 100000000) true))))))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLRLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (33 / 128), (67 / 256)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLRLRLTree : Tree :=
  (Tree.witness (-50000000 / 38852541) false)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLRLRL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (33 / 128), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (33 / 128), (133 / 512)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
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
              (Tree.witness (-192 / 149) false)
              (Tree.witness (192 / 41) true)))))
      (Tree.witness (-50000000 / 38852541) false))
    (Tree.split
      (Tree.witness (192 / 41) true)
      (Tree.witness (-50000000 / 38852541) false)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLRLRRL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLRLRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-192 / 149) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-39 / 64) true)
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.witness (-192 / 149) false)))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (192 / 41) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (192 / 41) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.witness (-39 / 64) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.witness (-192 / 149) false))
                  (Tree.witness (192 / 41) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 41) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (192 / 41) true)
                          (Tree.witness (15679283 / 100000000) false))
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-39 / 64) true)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.split
                        (Tree.witness (-39 / 64) true)
                        (Tree.witness (-1638027 / 6250000) true))))
                  (Tree.witness (192 / 41) true))))))
        (Tree.witness (192 / 41) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLRLRRRLLL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-195 / 512), (-389 / 1024), (33 / 64), (529 / 1024), (299 / 512), (599 / 1024), (133 / 512), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-195 / 512), (-389 / 1024), (33 / 64), (529 / 1024), (299 / 512), (599 / 1024), (133 / 512), (67 / 256)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLRLRRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLRLRRRLLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-50000000 / 38852541) false)
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLRLRRRLLRL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-195 / 512), (-389 / 1024), (33 / 64), (529 / 1024), (599 / 1024), (75 / 128), (133 / 512), (267 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-195 / 512), (-389 / 1024), (33 / 64), (529 / 1024), (599 / 1024), (75 / 128), (133 / 512), (267 / 1024)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLRLRRRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLRLRRRLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 149) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.witness (192 / 41) true)))
          (Tree.witness (192 / 41) true))
        (Tree.split
          (Tree.witness (-192 / 149) false)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (192 / 41) true)))))
      (Tree.witness (-192 / 149) false))
    (Tree.split
      (Tree.witness (192 / 41) true)
      (Tree.witness (-192 / 149) false)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLRLRRRLLRRL : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-195 / 512), (-389 / 1024), (33 / 64), (529 / 1024), (599 / 1024), (75 / 128), (267 / 1024), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-365 / 2048), (-195 / 512), (-389 / 1024), (33 / 64), (529 / 1024), (599 / 1024), (75 / 128), (267 / 1024), (67 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLRLRRRLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLRLRRRLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.witness (5 / 32) false)))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 149) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 149) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.witness (-50000000 / 38852541) false)))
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
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (5 / 32) false)))
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (192 / 41) true))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.witness (-192 / 149) false)
                      (Tree.witness (15679283 / 100000000) false))))))))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 149) false)
              (Tree.split
                (Tree.witness (5 / 32) false)
                (Tree.witness (-50000000 / 38852541) false)))
            (Tree.witness (15679283 / 100000000) false)))))
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.witness (5 / 32) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-39 / 64) true)
          (Tree.witness (192 / 41) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (5 / 32) false))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLRLRRRLLRRR : Exterior false true false (⟨(-365 / 2048), (-91 / 512), (-195 / 512), (-389 / 1024), (33 / 64), (529 / 1024), (599 / 1024), (75 / 128), (267 / 1024), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-365 / 2048), (-91 / 512), (-195 / 512), (-389 / 1024), (33 / 64), (529 / 1024), (599 / 1024), (75 / 128), (267 / 1024), (67 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLRLRRRLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLRLRRRLLRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-195 / 512), (-389 / 1024), (33 / 64), (529 / 1024), (599 / 1024), (75 / 128), (267 / 1024), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-195 / 512), (-389 / 1024), (33 / 64), (529 / 1024), (599 / 1024), (75 / 128), (267 / 1024), (67 / 256)⟩ : Box) 0 = (⟨(-183 / 1024), (-365 / 2048), (-195 / 512), (-389 / 1024), (33 / 64), (529 / 1024), (599 / 1024), (75 / 128), (267 / 1024), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-195 / 512), (-389 / 1024), (33 / 64), (529 / 1024), (599 / 1024), (75 / 128), (267 / 1024), (67 / 256)⟩ : Box) 0 = (⟨(-365 / 2048), (-91 / 512), (-195 / 512), (-389 / 1024), (33 / 64), (529 / 1024), (599 / 1024), (75 / 128), (267 / 1024), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-195 / 512), (-389 / 1024), (33 / 64), (529 / 1024), (599 / 1024), (75 / 128), (267 / 1024), (67 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLRLRRRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLRLRRRLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLRLRRRLLR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-195 / 512), (-389 / 1024), (33 / 64), (529 / 1024), (599 / 1024), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-195 / 512), (-389 / 1024), (33 / 64), (529 / 1024), (599 / 1024), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) 4 = (⟨(-183 / 1024), (-91 / 512), (-195 / 512), (-389 / 1024), (33 / 64), (529 / 1024), (599 / 1024), (75 / 128), (133 / 512), (267 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-195 / 512), (-389 / 1024), (33 / 64), (529 / 1024), (599 / 1024), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) 4 = (⟨(-183 / 1024), (-91 / 512), (-195 / 512), (-389 / 1024), (33 / 64), (529 / 1024), (599 / 1024), (75 / 128), (267 / 1024), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-195 / 512), (-389 / 1024), (33 / 64), (529 / 1024), (599 / 1024), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLRLRRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLRLRRRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLRLRRRLL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-195 / 512), (-389 / 1024), (33 / 64), (529 / 1024), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-195 / 512), (-389 / 1024), (33 / 64), (529 / 1024), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) 3 = (⟨(-183 / 1024), (-91 / 512), (-195 / 512), (-389 / 1024), (33 / 64), (529 / 1024), (299 / 512), (599 / 1024), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-195 / 512), (-389 / 1024), (33 / 64), (529 / 1024), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) 3 = (⟨(-183 / 1024), (-91 / 512), (-195 / 512), (-389 / 1024), (33 / 64), (529 / 1024), (599 / 1024), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-195 / 512), (-389 / 1024), (33 / 64), (529 / 1024), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLRLRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLRLRRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLRLRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (-192 / 149) false)
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.witness (-192 / 149) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLRLRRRLR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-195 / 512), (-389 / 1024), (529 / 1024), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-195 / 512), (-389 / 1024), (529 / 1024), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLRLRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLRLRRRL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-195 / 512), (-389 / 1024), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-195 / 512), (-389 / 1024), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) 2 = (⟨(-183 / 1024), (-91 / 512), (-195 / 512), (-389 / 1024), (33 / 64), (529 / 1024), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-195 / 512), (-389 / 1024), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) 2 = (⟨(-183 / 1024), (-91 / 512), (-195 / 512), (-389 / 1024), (529 / 1024), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-195 / 512), (-389 / 1024), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLRLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLRLRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLRLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192 / 41) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 149) false)
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (192 / 41) true)))
    (Tree.split
      (Tree.witness (-39 / 64) true)
      (Tree.witness (-192 / 149) false)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLRLRRRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-389 / 1024), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-389 / 1024), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLRLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLRLRRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) 1 = (⟨(-183 / 1024), (-91 / 512), (-195 / 512), (-389 / 1024), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) 1 = (⟨(-183 / 1024), (-91 / 512), (-389 / 1024), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLRLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLRLRR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) 0 = (⟨(-23 / 128), (-183 / 1024), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) 0 = (⟨(-183 / 1024), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLRLR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 4 = (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 4 = (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLRL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 3 = (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 3 = (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLRRTree : Tree :=
  (Tree.witness (-50000000 / 38852541) false)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLRR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 2 = (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 2 = (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLRR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLR_checked : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLLR
private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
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
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (25000000 / 5300587) true))))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-59 / 96) true)))
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLLLL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLLLRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-53 / 192) true)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLLLRLLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-23 / 64), (1 / 2), (33 / 64), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-23 / 64), (1 / 2), (33 / 64), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLLLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLLLRLLRLTree : Tree :=
  (Tree.split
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
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-7 / 24) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-7 / 24) true))))
        (Tree.witness (25000000 / 5300587) true))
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
    (Tree.witness (-7 / 24) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLLLRLLRL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (9 / 32), (5 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLLLRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLLLRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (-9 / 32) true)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-1638027 / 6250000) true)))))
                (Tree.witness (7 / 48) false))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-53 / 192) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.witness (-60607241 / 100000000) true))))))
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
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-9 / 32) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (32 / 7) true)))
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.witness (-55 / 192) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLLLRLLRR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLLLRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLLLRLLR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) 3 = (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) 3 = (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLLLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLLLRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLLLRLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-23 / 64), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-23 / 64), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) 2 = (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-23 / 64), (1 / 2), (33 / 64), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-23 / 64), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) 2 = (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-23 / 64), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLLLRLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLLLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLLLRLR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-23 / 64), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-23 / 64), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLLLRL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) 1 = (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-23 / 64), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) 1 = (⟨(-5 / 32), (-9 / 64), (-23 / 64), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLLLRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.witness (7 / 48) false)))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (9 / 64) false))
          (Tree.witness (-7 / 24) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-55 / 192) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-55 / 192) true)
            (Tree.split
              (Tree.witness (-19 / 64) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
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
            (Tree.witness (-9 / 32) true)
            (Tree.split
              (Tree.witness (-7 / 24) true)
              (Tree.split
                (Tree.witness (-9 / 32) true)
                (Tree.witness (-60607241 / 100000000) true)))))))
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLLLRR : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-9 / 64), (-1 / 8), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLLLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) 0 = (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) 0 = (⟨(-9 / 64), (-1 / 8), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLLL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (5 / 16)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (5 / 16)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (5 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLLRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLLRRLLTree : Tree :=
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
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-60607241 / 100000000) true))
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (7 / 48) false)
                  (Tree.witness (32 / 7) true))
                (Tree.witness (7 / 48) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-53 / 192) true)
                      (Tree.witness (32 / 7) true))
                    (Tree.split
                      (Tree.witness (-13 / 48) true)
                      (Tree.witness (-60607241 / 100000000) true))))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-53 / 192) true)
                      (Tree.split
                        (Tree.witness (32 / 7) true)
                        (Tree.witness (-59 / 96) true)))
                    (Tree.witness (7 / 48) false))))))
          (Tree.split
            (Tree.witness (7 / 48) false)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-119 / 192) true))))
        (Tree.witness (-9 / 32) true))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLLRRLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-23 / 64), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-23 / 64), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (192 / 41) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.witness (-60607241 / 100000000) true)))))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.witness (-119 / 192) true))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-55 / 192) true))))
            (Tree.witness (25000000 / 5300587) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (7 / 48) false)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-121 / 192) true)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-53 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.split
                      (Tree.witness (-53 / 192) true)
                      (Tree.witness (25000000 / 5300587) true)))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (7 / 48) false)
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.witness (7 / 48) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (9 / 64) false)))
            (Tree.witness (32 / 7) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLLRRLR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-23 / 64), (-11 / 32), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-23 / 64), (-11 / 32), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLLRRL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 1 = (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-23 / 64), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 1 = (⟨(-5 / 32), (-9 / 64), (-23 / 64), (-11 / 32), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLLRRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (-53 / 192) true)
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (15679283 / 100000000) false)))
    (Tree.split
      (Tree.witness (7 / 48) false)
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-55 / 192) true))
                  (Tree.witness (7 / 48) false)))
              (Tree.witness (192 / 41) true))
            (Tree.witness (9 / 64) false)))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLLRRR : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-9 / 64), (-1 / 8), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLLRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 0 = (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 0 = (⟨(-9 / 64), (-1 / 8), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 3 = (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 3 = (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-60607241 / 100000000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-9 / 32) true)
                (Tree.split
                  (Tree.witness (-19 / 64) true)
                  (Tree.split
                    (Tree.witness (-55 / 192) true)
                    (Tree.witness (-60607241 / 100000000) true)))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-53 / 192) true)))
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-7 / 24) true)
                  (Tree.split
                    (Tree.witness (-9 / 32) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-1638027 / 6250000) true)))))
                (Tree.split
                  (Tree.witness (-7 / 24) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-9 / 32) true)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.witness (-60607241 / 100000000) true))))))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-55 / 192) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (192 / 41) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-55 / 192) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (5 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLRRLTree : Tree :=
  (Tree.witness (-60607241 / 100000000) true)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLRRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLRRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-13 / 48) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-13 / 48) true)))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-119 / 192) true))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-9 / 32) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-9 / 32) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-1638027 / 6250000) true)))))
      (Tree.split
        (Tree.witness (-9 / 32) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-53 / 192) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-7 / 24) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLRRRLLLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (5 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLRRRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLRRRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-13 / 48) true))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (7 / 48) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (7 / 48) false)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-53 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-119 / 192) true))
                (Tree.witness (-119 / 192) true))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-53 / 192) true)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-1638027 / 6250000) true)))))
      (Tree.split
        (Tree.witness (-9 / 32) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (7 / 48) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (7 / 48) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLRRRLLLR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLRRRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLRRRLLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 3 = (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 3 = (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLRRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLRRRLLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-9 / 32) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-55 / 192) true)))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-53 / 192) true)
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
                (Tree.witness (-55 / 192) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-9 / 32) true)))
            (Tree.witness (-119 / 192) true)))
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
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLRRRLLR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-23 / 64), (35 / 64), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-23 / 64), (35 / 64), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLRRRLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-23 / 64), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-23 / 64), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 2 = (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-23 / 64), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 2 = (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-23 / 64), (35 / 64), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-23 / 64), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLRRRLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLRRRLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-60607241 / 100000000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-53 / 192) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-55 / 192) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-9 / 32) true)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-53 / 192) true)
                (Tree.witness (-60607241 / 100000000) true)))))
        (Tree.witness (32 / 7) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-9 / 32) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-9 / 32) true)))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLRRRLRLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (5 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLRRRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLRRRLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-60607241 / 100000000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-53 / 192) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-1638027 / 6250000) true))))
                  (Tree.witness (32 / 7) true))
                (Tree.witness (-119 / 192) true))
              (Tree.witness (-9 / 32) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-53 / 192) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-1638027 / 6250000) true))))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (32 / 7) true)
                      (Tree.witness (7 / 48) false))
                    (Tree.witness (-5 / 8) true)))
                (Tree.witness (7 / 48) false))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-53 / 192) true)
                (Tree.split
                  (Tree.witness (-9 / 32) true)
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.split
              (Tree.witness (-5 / 8) true)
              (Tree.split
                (Tree.witness (-53 / 192) true)
                (Tree.split
                  (Tree.witness (-9 / 32) true)
                  (Tree.split
                    (Tree.witness (-53 / 192) true)
                    (Tree.witness (-60607241 / 100000000) true)))))))
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.witness (-5 / 8) true)
              (Tree.witness (32 / 7) true)))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-53 / 192) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-53 / 192) true)))
          (Tree.witness (-119 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLRRRLRLR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLRRRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLRRRLRL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 3 = (⟨(-5 / 32), (-9 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 3 = (⟨(-5 / 32), (-9 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLRRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLRRRLRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLRRRLRRTree : Tree :=
  (Tree.witness (-59 / 96) true)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLRRRLRR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLRRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLRRRLR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-23 / 64), (-11 / 32), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-23 / 64), (-11 / 32), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 2 = (⟨(-5 / 32), (-9 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-23 / 64), (-11 / 32), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 2 = (⟨(-5 / 32), (-9 / 64), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-23 / 64), (-11 / 32), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLRRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLRRRL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 1 = (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-23 / 64), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 1 = (⟨(-5 / 32), (-9 / 64), (-23 / 64), (-11 / 32), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLRRRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-53 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-9 / 32) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-53 / 192) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (15679283 / 100000000) false))))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.witness (-5 / 8) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLRRRR : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-9 / 64), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLRRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 0 = (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 0 = (⟨(-9 / 64), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 3 = (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 3 = (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 2 = (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 2 = (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (7 / 48) false)))
            (Tree.witness (25000000 / 5300587) true)))))
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.witness (-60607241 / 100000000) true))))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 1 = (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 1 = (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLRR)

public theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLR_checked : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLLLRLLRLR

end CFM.Six.PhaseCover
