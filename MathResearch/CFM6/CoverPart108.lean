module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover4RLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-67 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.witness (7 / 16) false)
          (Tree.split
            (Tree.witness (41 / 96) false)
            (Tree.split
              (Tree.witness (43 / 96) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (185 / 192) true)
                  (Tree.witness (-77 / 192) true))
                (Tree.witness (5 / 12) false)))))
        (Tree.witness (19 / 48) false)))
    (Tree.split
      (Tree.witness (-73 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-71 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-3 / 8) true)
                (Tree.witness (5 / 12) false))
              (Tree.witness (-73 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-25 / 64) true)
                (Tree.witness (15 / 16) true))
              (Tree.witness (-19 / 48) true))))
        (Tree.witness (-13 / 32) true))))

private theorem cover4RLLLLLL : Exterior false true true (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false true true (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 cover4RLLLLLLTree (by decide +kernel)

private def cover4RLLLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-37 / 96) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-65 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-71 / 192) true)
                (Tree.split
                  (Tree.witness (-37 / 96) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-96 / 95) true)
                        (Tree.witness (-3 / 8) true))
                      (Tree.witness (33 / 64) false))
                    (Tree.split
                      (Tree.witness (-23 / 64) true)
                      (Tree.witness (192 / 89) false)))))
              (Tree.witness (-19 / 48) true)))
          (Tree.witness (-35 / 96) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-11 / 32) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-73 / 192) true)
                (Tree.witness (96 / 41) false))
              (Tree.witness (-19 / 48) true)))
          (Tree.witness (-35 / 96) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 63) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 15) false)
                  (Tree.witness (-192 / 191) true))
                (Tree.witness (-48 / 47) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-77 / 192) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1) true)
                      (Tree.split
                        (Tree.witness (-48 / 47) true)
                        (Tree.witness (-79 / 192) true)))
                    (Tree.witness (-3 / 8) true)))
                (Tree.witness (-96 / 89) true))))
          (Tree.split
            (Tree.witness (-24 / 23) true)
            (Tree.split
              (Tree.witness (48 / 23) false)
              (Tree.split
                (Tree.witness (-37 / 96) true)
                (Tree.witness (-12 / 11) true)))))))
    (Tree.split
      (Tree.witness (-5 / 12) true)
      (Tree.split
        (Tree.witness (-79 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-12 / 11) true)
              (Tree.witness (-27 / 64) true))
            (Tree.witness (-19 / 48) true))
          (Tree.witness (-37 / 96) true)))))

private theorem cover4RLLLLLRLL : Exterior false true true (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) :=
  check_sound false true true (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 cover4RLLLLLRLLTree (by decide +kernel)

private def cover4RLLLLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (11 / 24) false)
          (Tree.split
            (Tree.witness (-79 / 192) true)
            (Tree.witness (7 / 16) false)))
        (Tree.split
          (Tree.witness (97 / 192) false)
          (Tree.witness (192 / 97) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 41) false)
              (Tree.witness (23 / 48) false))
            (Tree.witness (43 / 96) false))
          (Tree.split
            (Tree.split
              (Tree.witness (16 / 7) false)
              (Tree.witness (-79 / 192) true))
            (Tree.witness (91 / 96) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 43) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-5 / 12) true)
                  (Tree.split
                    (Tree.witness (47 / 96) false)
                    (Tree.witness (96 / 49) false)))
                (Tree.split
                  (Tree.witness (192 / 91) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 181) true)
                      (Tree.witness (47 / 96) false))
                    (Tree.witness (64 / 31) false)))))
            (Tree.witness (48 / 23) false))
          (Tree.witness (192 / 95) false))))
    (Tree.split
      (Tree.witness (-11 / 24) true)
      (Tree.split
        (Tree.witness (-7 / 16) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-41 / 96) true)
            (Tree.witness (41 / 96) false))
          (Tree.split
            (Tree.witness (-83 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-11 / 24) true)
                (Tree.witness (64 / 33) false))
              (Tree.witness (-49 / 96) true)))))))

private theorem cover4RLLLLLRLR : Exterior false true true (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) :=
  check_sound false true true (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 cover4RLLLLLRLRTree (by decide +kernel)


private theorem cover4RLLLLLRL : Exterior false true true (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover4RLLLLLRLL) (hr.symm ▸ cover4RLLLLLRLR)

private def cover4RLLLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-65 / 192) true)
      (Tree.witness (-79 / 192) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-73 / 192) true)
          (Tree.split
            (Tree.witness (64 / 33) false)
            (Tree.witness (-13 / 32) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-25 / 64) true)
              (Tree.witness (96 / 47) false))
            (Tree.witness (-77 / 192) true))
          (Tree.split
            (Tree.witness (96 / 49) false)
            (Tree.split
              (Tree.witness (-77 / 192) true)
              (Tree.witness (96 / 49) false)))))
      (Tree.split
        (Tree.witness (-15 / 32) true)
        (Tree.split
          (Tree.witness (-29 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-85 / 192) true)
              (Tree.split
                (Tree.witness (192 / 101) false)
                (Tree.witness (-49 / 96) true)))
            (Tree.witness (-89 / 192) true))))))

private theorem cover4RLLLLLRR : Exterior false true true (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false true true (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 cover4RLLLLLRRTree (by decide +kernel)


private theorem cover4RLLLLLR : Exterior false true true (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover4RLLLLLRL) (hr.symm ▸ cover4RLLLLLRR)


private theorem cover4RLLLLL : Exterior false true true (⟨(0), (1 / 2), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(0), (1 / 2), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover4RLLLLLL) (hr.symm ▸ cover4RLLLLLR)

private def cover4RLLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-24 / 23) true)
              (Tree.witness (15 / 16) true))
            (Tree.split
              (Tree.witness (-65 / 192) true)
              (Tree.witness (181 / 192) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 185) true)
              (Tree.witness (91 / 96) true))
            (Tree.split
              (Tree.witness (-11 / 32) true)
              (Tree.split
                (Tree.witness (185 / 192) true)
                (Tree.witness (-71 / 192) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (91 / 96) true)
            (Tree.witness (-64 / 57) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 95) true)
              (Tree.witness (89 / 96) true))
            (Tree.split
              (Tree.witness (-192 / 187) true)
              (Tree.witness (89 / 96) true)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-8 / 7) true)
              (Tree.witness (5 / 12) false))
            (Tree.witness (-3 / 8) true))
          (Tree.witness (-3 / 8) true))
        (Tree.witness (-192 / 163) true)))
    (Tree.split
      (Tree.witness (175 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.witness (25 / 64) false)
          (Tree.split
            (Tree.witness (5 / 12) false)
            (Tree.split
              (Tree.witness (-25 / 64) true)
              (Tree.witness (73 / 192) false))))
        (Tree.split
          (Tree.witness (7 / 16) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (83 / 96) true)
                (Tree.witness (5 / 12) false))
              (Tree.witness (77 / 192) false))
            (Tree.split
              (Tree.split
                (Tree.witness (41 / 48) true)
                (Tree.split
                  (Tree.witness (-27 / 64) true)
                  (Tree.witness (-50000000 / 38852541) true)))
              (Tree.witness (5 / 12) false)))))))

private theorem cover4RLLLLRLL : Exterior false true true (⟨(1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false true true (⟨(1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 cover4RLLLLRLLTree (by decide +kernel)

private def cover4RLLLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-23 / 64) true)
        (Tree.split
          (Tree.witness (-31 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-11 / 32) true)
              (Tree.split
                (Tree.witness (96 / 43) false)
                (Tree.witness (-35 / 96) true)))
            (Tree.witness (-3 / 8) true))))
      (Tree.witness (-71 / 192) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (89 / 96) true)
            (Tree.split
              (Tree.witness (-73 / 192) true)
              (Tree.witness (15 / 16) true)))
          (Tree.split
            (Tree.witness (181 / 192) true)
            (Tree.split
              (Tree.witness (-19 / 48) true)
              (Tree.split
                (Tree.witness (192 / 95) false)
                (Tree.witness (-37 / 96) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (173 / 192) true)
            (Tree.split
              (Tree.witness (-11 / 32) true)
              (Tree.witness (43 / 48) true)))
          (Tree.split
            (Tree.witness (173 / 192) true)
            (Tree.split
              (Tree.witness (-23 / 64) true)
              (Tree.witness (43 / 48) true)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-77 / 192) true)
              (Tree.witness (71 / 192) false))
            (Tree.witness (-79 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-27 / 64) true)
              (Tree.witness (163 / 192) true))
            (Tree.witness (-83 / 192) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 155) true)
              (Tree.witness (5 / 12) false))
            (Tree.split
              (Tree.witness (-13 / 32) true)
              (Tree.split
                (Tree.witness (41 / 48) true)
                (Tree.witness (-13 / 32) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-71 / 192) true)
              (Tree.witness (13 / 16) true))
            (Tree.witness (-73 / 192) true))))))

private theorem cover4RLLLLRLR : Exterior false true true (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false true true (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 cover4RLLLLRLRTree (by decide +kernel)


private theorem cover4RLLLLRL : Exterior false true true (⟨(1 / 2), (1), (-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(1 / 2), (1), (-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover4RLLLLRLL) (hr.symm ▸ cover4RLLLLRLR)

private def cover4RLLLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 63) true)
            (Tree.split
              (Tree.witness (32 / 13) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-73 / 192) true)
                  (Tree.witness (-192 / 179) true))
                (Tree.witness (-16 / 15) true))))
          (Tree.split
            (Tree.witness (-32 / 31) true)
            (Tree.split
              (Tree.witness (96 / 41) false)
              (Tree.split
                (Tree.witness (-37 / 96) true)
                (Tree.witness (-96 / 89) true)))))
        (Tree.witness (-24 / 23) true))
      (Tree.witness (-16 / 15) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 169) true)
            (Tree.witness (-37 / 96) true))
          (Tree.witness (-73 / 192) true))
        (Tree.witness (-6 / 5) true))
      (Tree.witness (-64 / 55) true)))

private theorem cover4RLLLLRRLL : Exterior false true true (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) :=
  check_sound false true true (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 cover4RLLLLRRLLTree (by decide +kernel)

private def cover4RLLLLRRLRLTree : Tree :=
  (Tree.witness (32 / 15) false)

private theorem cover4RLLLLRRLRL : Exterior false true true (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true true (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 cover4RLLLLRRLRLTree (by decide +kernel)

private def cover4RLLLLRRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-83 / 192) true)
            (Tree.split
              (Tree.witness (11 / 24) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-13 / 32) true)
                  (Tree.witness (85 / 192) false))
                (Tree.split
                  (Tree.witness (-79 / 192) true)
                  (Tree.witness (89 / 192) false)))))
          (Tree.witness (-11 / 24) true))
        (Tree.witness (5 / 12) false))
      (Tree.split
        (Tree.witness (-13 / 32) true)
        (Tree.split
          (Tree.witness (41 / 48) true)
          (Tree.witness (-91 / 192) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-27 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 59) true)
                  (Tree.split
                    (Tree.witness (96 / 47) false)
                    (Tree.witness (-29 / 64) true)))
                (Tree.split
                  (Tree.witness (-192 / 179) true)
                  (Tree.split
                    (Tree.witness (48 / 23) false)
                    (Tree.witness (-43 / 96) true)))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 173) true)
                  (Tree.split
                    (Tree.witness (29 / 32) true)
                    (Tree.witness (-85 / 192) true)))
                (Tree.split
                  (Tree.witness (-192 / 175) true)
                  (Tree.witness (48 / 23) false)))
              (Tree.witness (-96 / 85) true)))
          (Tree.witness (-7 / 16) true))
        (Tree.split
          (Tree.split
            (Tree.witness (11 / 24) false)
            (Tree.witness (96 / 47) false))
          (Tree.witness (-23 / 48) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-41 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 179) true)
                  (Tree.split
                    (Tree.witness (-192 / 173) true)
                    (Tree.witness (-43 / 96) true)))
                (Tree.witness (-8 / 7) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-12 / 11) true)
                  (Tree.witness (175 / 192) true))
                (Tree.split
                  (Tree.witness (-79 / 192) true)
                  (Tree.witness (192 / 91) false)))
              (Tree.witness (-32 / 29) true)))
          (Tree.witness (-85 / 192) true))
        (Tree.split
          (Tree.witness (192 / 95) false)
          (Tree.split
            (Tree.witness (-95 / 192) true)
            (Tree.split
              (Tree.witness (-31 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-91 / 192) true)
                  (Tree.witness (79 / 192) false))
                (Tree.split
                  (Tree.witness (-91 / 192) true)
                  (Tree.witness (64 / 35) false)))))))))

private theorem cover4RLLLLRRLRRL : Exterior false true true (⟨(1 / 2), (3 / 4), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true true (⟨(1 / 2), (3 / 4), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 cover4RLLLLRRLRRLTree (by decide +kernel)

private def cover4RLLLLRRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (29 / 32) true)
        (Tree.split
          (Tree.witness (-85 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.witness (79 / 192) false))
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.witness (5 / 12) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.split
                  (Tree.witness (55 / 64) true)
                  (Tree.witness (-91 / 192) true)))
              (Tree.witness (-96 / 77) true)))))
      (Tree.witness (163 / 192) true))
    (Tree.split
      (Tree.split
        (Tree.witness (169 / 192) true)
        (Tree.witness (-27 / 64) true))
      (Tree.witness (53 / 64) true)))

private theorem cover4RLLLLRRLRRRL : Exterior false true true (⟨(3 / 4), (1), (-1 / 2), (-1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true true (⟨(3 / 4), (1), (-1 / 2), (-1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 cover4RLLLLRRLRRRLTree (by decide +kernel)

private def cover4RLLLLRRLRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 89) true)
              (Tree.witness (173 / 192) true))
            (Tree.witness (-192 / 167) true))
          (Tree.witness (-192 / 179) true))
        (Tree.witness (-8 / 7) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-83 / 192) true)
          (Tree.witness (-192 / 157) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) true)
              (Tree.split
                (Tree.witness (-6 / 5) true)
                (Tree.witness (-91 / 192) true)))
            (Tree.witness (-50000000 / 38852541) true))
          (Tree.witness (-50000000 / 38852541) true))))
    (Tree.split
      (Tree.witness (32 / 15) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (41 / 96) false)
            (Tree.split
              (Tree.witness (-89 / 192) true)
              (Tree.witness (25 / 64) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-23 / 48) true)
                    (Tree.split
                      (Tree.witness (-91 / 192) true)
                      (Tree.witness (96 / 49) false)))
                  (Tree.witness (192 / 95) false))
                (Tree.witness (-49 / 96) true))
              (Tree.witness (27 / 64) false))
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 95) false)
                (Tree.witness (-1 / 2) true))
              (Tree.split
                (Tree.witness (161 / 192) true)
                (Tree.witness (-33 / 64) true)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (27 / 32) true)
                (Tree.witness (-95 / 192) true))
              (Tree.witness (79 / 192) false))
            (Tree.witness (41 / 48) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 15) false)
                (Tree.split
                  (Tree.witness (-95 / 192) true)
                  (Tree.split
                    (Tree.witness (-47 / 96) true)
                    (Tree.witness (-1 / 8) false))))
              (Tree.split
                (Tree.witness (161 / 192) true)
                (Tree.witness (-95 / 192) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-6 / 5) true)
                (Tree.split
                  (Tree.witness (-23 / 48) true)
                  (Tree.witness (-24 / 19) true)))
              (Tree.witness (27 / 32) true)))))))

private theorem cover4RLLLLRRLRRRRL : Exterior false true true (⟨(3 / 4), (1), (-1 / 4), (0), (-1), (-3 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true true (⟨(3 / 4), (1), (-1 / 4), (0), (-1), (-3 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 3 cover4RLLLLRRLRRRRLTree (by decide +kernel)

private def cover4RLLLLRRLRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-96 / 85) true)
      (Tree.witness (-50000000 / 38852541) true))
    (Tree.split
      (Tree.witness (83 / 96) true)
      (Tree.split
        (Tree.split
          (Tree.witness (83 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 79) true)
                (Tree.witness (-47 / 96) true))
              (Tree.witness (163 / 192) true))
            (Tree.split
              (Tree.witness (-192 / 157) true)
              (Tree.witness (79 / 96) true))))
        (Tree.witness (192 / 97) false))))

private theorem cover4RLLLLRRLRRRRR : Exterior false true true (⟨(3 / 4), (1), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true true (⟨(3 / 4), (1), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 3 cover4RLLLLRRLRRRRRTree (by decide +kernel)


private theorem cover4RLLLLRRLRRRR : Exterior false true true (⟨(3 / 4), (1), (-1 / 4), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(3 / 4), (1), (-1 / 4), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 = (⟨(3 / 4), (1), (-1 / 4), (0), (-1), (-3 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(3 / 4), (1), (-1 / 4), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 = (⟨(3 / 4), (1), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(3 / 4), (1), (-1 / 4), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 (hl.symm ▸ cover4RLLLLRRLRRRRL) (hr.symm ▸ cover4RLLLLRRLRRRRR)


private theorem cover4RLLLLRRLRRR : Exterior false true true (⟨(3 / 4), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(3 / 4), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 = (⟨(3 / 4), (1), (-1 / 2), (-1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(3 / 4), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 = (⟨(3 / 4), (1), (-1 / 4), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(3 / 4), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 (hl.symm ▸ cover4RLLLLRRLRRRL) (hr.symm ▸ cover4RLLLLRRLRRRR)


private theorem cover4RLLLLRRLRR : Exterior false true true (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 = (⟨(1 / 2), (3 / 4), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 = (⟨(3 / 4), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 (hl.symm ▸ cover4RLLLLRRLRRL) (hr.symm ▸ cover4RLLLLRRLRRR)


private theorem cover4RLLLLRRLR : Exterior false true true (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover4RLLLLRRLRL) (hr.symm ▸ cover4RLLLLRRLRR)


private theorem cover4RLLLLRRL : Exterior false true true (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover4RLLLLRRLL) (hr.symm ▸ cover4RLLLLRRLR)

private def cover4RLLLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-17 / 48) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-1 / 64) false)
            (Tree.split
              (Tree.witness (-1 / 64) false)
              (Tree.witness (-48 / 43) true)))
          (Tree.witness (-23 / 64) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 61) true)
            (Tree.split
              (Tree.witness (96 / 41) false)
              (Tree.witness (-48 / 43) true)))
          (Tree.witness (-35 / 96) true))
        (Tree.witness (-1 / 32) false)))
    (Tree.split
      (Tree.split
        (Tree.witness (-77 / 192) true)
        (Tree.split
          (Tree.witness (-50000000 / 38852541) true)
          (Tree.witness (-79 / 192) true)))
      (Tree.witness (-50000000 / 38852541) true)))

private theorem cover4RLLLLRRRL : Exterior false true true (⟨(1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) :=
  check_sound false true true (⟨(1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 cover4RLLLLRRRLTree (by decide +kernel)

private def cover4RLLLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 95) false)
          (Tree.split
            (Tree.witness (-19 / 48) true)
            (Tree.witness (96 / 49) false)))
        (Tree.witness (32 / 17) false))
      (Tree.witness (64 / 33) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-83 / 192) true)
            (Tree.split
              (Tree.witness (41 / 48) true)
              (Tree.witness (-23 / 48) true)))
          (Tree.witness (-29 / 64) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-41 / 96) true)
                (Tree.split
                  (Tree.witness (-27 / 64) true)
                  (Tree.witness (-8 / 7) true)))
              (Tree.witness (-29 / 64) true))
            (Tree.split
              (Tree.witness (96 / 49) false)
              (Tree.witness (-23 / 48) true)))
          (Tree.split
            (Tree.witness (-85 / 192) true)
            (Tree.split
              (Tree.witness (24 / 13) false)
              (Tree.witness (-95 / 192) true)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-79 / 192) true)
                (Tree.witness (-96 / 79) true))
              (Tree.witness (-50000000 / 38852541) true))
            (Tree.witness (157 / 192) true))
          (Tree.split
            (Tree.witness (-83 / 192) true)
            (Tree.split
              (Tree.witness (24 / 13) false)
              (Tree.witness (-15 / 32) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (-6 / 5) true)
            (Tree.split
              (Tree.witness (64 / 31) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-11 / 24) true)
                  (Tree.witness (24 / 13) false))
                (Tree.witness (64 / 33) false))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-41 / 96) true)
                (Tree.witness (64 / 35) false))
              (Tree.witness (-50000000 / 38852541) true))
            (Tree.split
              (Tree.witness (64 / 33) false)
              (Tree.witness (-11 / 24) true)))))))

private theorem cover4RLLLLRRRR : Exterior false true true (⟨(1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) :=
  check_sound false true true (⟨(1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 cover4RLLLLRRRRTree (by decide +kernel)


private theorem cover4RLLLLRRR : Exterior false true true (⟨(1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover4RLLLLRRRL) (hr.symm ▸ cover4RLLLLRRRR)


private theorem cover4RLLLLRR : Exterior false true true (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover4RLLLLRRL) (hr.symm ▸ cover4RLLLLRRR)


private theorem cover4RLLLLR : Exterior false true true (⟨(1 / 2), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(1 / 2), (1), (-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(1 / 2), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover4RLLLLRL) (hr.symm ▸ cover4RLLLLRR)


private theorem cover4RLLLL : Exterior false true true (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(0), (1 / 2), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(1 / 2), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover4RLLLLL) (hr.symm ▸ cover4RLLLLR)

private def cover4RLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (17 / 48) false)
          (Tree.witness (9 / 32) false))
        (Tree.witness (31 / 96) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-11 / 24) true)
            (Tree.split
              (Tree.split
                (Tree.witness (19 / 64) false)
                (Tree.witness (-11 / 24) true))
              (Tree.witness (-11 / 24) true)))
          (Tree.witness (47 / 192) false))
        (Tree.split
          (Tree.witness (-23 / 48) true)
          (Tree.witness (47 / 192) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-11 / 24) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-32) true)
                (Tree.split
                  (Tree.witness (7 / 24) false)
                  (Tree.witness (-101 / 192) true)))
              (Tree.witness (-192 / 65) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-32) true)
                  (Tree.witness (-13 / 24) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-47 / 96) true)
                      (Tree.split
                        (Tree.witness (49 / 192) false)
                        (Tree.witness (-192 / 67) false)))
                    (Tree.witness (1 / 4) false))
                  (Tree.split
                    (Tree.witness (-101 / 192) true)
                    (Tree.witness (17 / 64) false))))
              (Tree.witness (-96 / 29) false))))
        (Tree.witness (-49 / 96) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-15 / 32) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (53 / 192) false)
                (Tree.witness (-1 / 2) true))
              (Tree.witness (-192 / 59) false))
            (Tree.split
              (Tree.witness (25 / 96) false)
              (Tree.witness (-96 / 29) false))))
        (Tree.witness (-49 / 96) true))))

private theorem cover4RLLLRL : Exterior false true true (⟨(0), (1 / 2), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false true true (⟨(0), (1 / 2), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 cover4RLLLRLTree (by decide +kernel)

private def cover4RLLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (67 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.witness (64 / 17) false))
                (Tree.split
                  (Tree.witness (-43 / 96) true)
                  (Tree.witness (11 / 32) false)))
              (Tree.split
                (Tree.witness (-64 / 49) true)
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.witness (5 / 16) false)))))
          (Tree.witness (-192 / 137) true))
        (Tree.witness (16 / 5) false))
      (Tree.split
        (Tree.split
          (Tree.witness (67 / 192) false)
          (Tree.split
            (Tree.witness (11 / 32) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (3 / 8) false)
                  (Tree.split
                    (Tree.witness (-91 / 192) true)
                    (Tree.witness (64 / 19) false)))
                (Tree.witness (65 / 192) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-4 / 3) true)
                  (Tree.witness (1 / 3) false))
                (Tree.witness (21 / 64) false)))))
        (Tree.split
          (Tree.witness (19 / 64) false)
          (Tree.split
            (Tree.witness (29 / 96) false)
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 13) false)
                (Tree.witness (19 / 64) false))
              (Tree.split
                (Tree.witness (16 / 5) false)
                (Tree.witness (53 / 192) false)))))))
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 145) true)
        (Tree.split
          (Tree.witness (47 / 192) false)
          (Tree.witness (-192 / 139) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (5 / 16) false)
              (Tree.witness (-91 / 192) true))
            (Tree.witness (-91 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.witness (23 / 64) false)
              (Tree.witness (-192 / 139) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-4 / 3) true)
                (Tree.witness (65 / 192) false))
              (Tree.witness (-15 / 32) true))))
        (Tree.split
          (Tree.witness (1 / 4) false)
          (Tree.split
            (Tree.witness (49 / 192) false)
            (Tree.split
              (Tree.witness (53 / 192) false)
              (Tree.witness (-192 / 127) true)))))))

private theorem cover4RLLLRRL : Exterior false true true (⟨(1 / 2), (1), (-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false true true (⟨(1 / 2), (1), (-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 cover4RLLLRRLTree (by decide +kernel)

private def cover4RLLLRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 19) false)
                  (Tree.witness (-31 / 64) true))
                (Tree.witness (24 / 7) false)))
            (Tree.witness (-15 / 32) true))
          (Tree.split
            (Tree.witness (-4 / 3) true)
            (Tree.witness (-15 / 32) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) true)
              (Tree.witness (-192 / 67) false))
            (Tree.witness (-11 / 24) true))
          (Tree.split
            (Tree.witness (-50000000 / 38852541) true)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) true)
              (Tree.witness (-1 / 2) true)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) true)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) true)
              (Tree.witness (192 / 59) false)))
          (Tree.witness (-48 / 37) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) true)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-47 / 96) true)
                  (Tree.witness (-4 / 3) true))
                (Tree.witness (-192 / 145) true))))
          (Tree.witness (-50000000 / 38852541) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 19) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (13 / 48) false)
                  (Tree.witness (-96 / 31) false))
                (Tree.witness (192 / 55) false))
              (Tree.witness (32 / 9) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-97 / 192) true)
                (Tree.witness (96 / 31) false))
              (Tree.witness (192 / 59) false))))
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 7) true)
            (Tree.witness (-13 / 24) true))
          (Tree.split
            (Tree.witness (-16 / 5) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-103 / 192) true)
                (Tree.split
                  (Tree.witness (-25 / 48) true)
                  (Tree.witness (-32 / 11) false)))
              (Tree.split
                (Tree.witness (-103 / 192) true)
                (Tree.witness (32 / 11) false))))))
      (Tree.split
        (Tree.witness (64 / 19) false)
        (Tree.split
          (Tree.witness (16 / 5) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 49) true)
              (Tree.witness (-64) true))
            (Tree.split
              (Tree.witness (-64 / 45) true)
              (Tree.witness (192 / 61) false)))))))

private theorem cover4RLLLRRRLL : Exterior false true true (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) :=
  check_sound false true true (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 cover4RLLLRRRLLTree (by decide +kernel)

private def cover4RLLLRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-47 / 96) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-89 / 192) true)
          (Tree.witness (-89 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-47 / 96) true)
                (Tree.split
                  (Tree.witness (-23 / 48) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-50000000 / 38852541) true)
                      (Tree.witness (-1 / 2) true))
                    (Tree.witness (-50000000 / 38852541) true))))
              (Tree.witness (-101 / 192) true))
            (Tree.witness (-33 / 64) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 73) true)
              (Tree.witness (-49 / 96) true))
            (Tree.witness (-97 / 192) true)))))
    (Tree.split
      (Tree.witness (-103 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 29) false)
            (Tree.witness (-37 / 64) true))
          (Tree.split
            (Tree.witness (96 / 35) false)
            (Tree.witness (-107 / 192) true)))
        (Tree.split
          (Tree.witness (-107 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-103 / 192) true)
              (Tree.witness (96 / 35) false))
            (Tree.witness (-113 / 192) true))))))

private theorem cover4RLLLRRRLR : Exterior false true true (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) :=
  check_sound false true true (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) 4 cover4RLLLRRRLRTree (by decide +kernel)


private theorem cover4RLLLRRRL : Exterior false true true (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover4RLLLRRRLL) (hr.symm ▸ cover4RLLLRRRLR)

private def cover4RLLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-64 / 47) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 35) true)
                (Tree.witness (41 / 192) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-97 / 192) true)
                  (Tree.witness (-48 / 35) true))
                (Tree.witness (49 / 192) false)))
            (Tree.witness (-16 / 11) true))
          (Tree.split
            (Tree.witness (-96 / 29) false)
            (Tree.witness (-16 / 11) true)))
        (Tree.witness (-96 / 65) true)))
    (Tree.split
      (Tree.witness (-89 / 192) true)
      (Tree.split
        (Tree.witness (-25 / 48) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 67) true)
                (Tree.witness (64 / 25) false))
              (Tree.witness (-35 / 64) true))
            (Tree.witness (-96 / 61) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-17 / 32) true)
                (Tree.split
                  (Tree.witness (-107 / 192) true)
                  (Tree.witness (-96 / 65) true)))
              (Tree.witness (-37 / 64) true))
            (Tree.witness (-103 / 192) true))))))

private theorem cover4RLLLRRRR : Exterior false true true (⟨(1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false true true (⟨(1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) 3 cover4RLLLRRRRTree (by decide +kernel)


private theorem cover4RLLLRRR : Exterior false true true (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover4RLLLRRRL) (hr.symm ▸ cover4RLLLRRRR)


private theorem cover4RLLLRR : Exterior false true true (⟨(1 / 2), (1), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(1 / 2), (1), (-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(1 / 2), (1), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover4RLLLRRL) (hr.symm ▸ cover4RLLLRRR)


private theorem cover4RLLLR : Exterior false true true (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(0), (1 / 2), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(1 / 2), (1), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover4RLLLRL) (hr.symm ▸ cover4RLLLRR)


private theorem cover4RLLL : Exterior false true true (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover4RLLLL) (hr.symm ▸ cover4RLLLR)

private def cover4RLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (35 / 96) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (73 / 192) false)
              (Tree.witness (16 / 9) false))
            (Tree.split
              (Tree.witness (7 / 16) false)
              (Tree.witness (16 / 9) false)))
          (Tree.witness (35 / 96) false))
        (Tree.witness (61 / 192) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 109) false)
          (Tree.witness (25 / 64) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (21 / 64) false)
              (Tree.witness (64 / 37) false))
            (Tree.split
              (Tree.witness (11 / 32) false)
              (Tree.witness (12 / 7) false)))
          (Tree.witness (65 / 192) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 35) false)
          (Tree.split
            (Tree.split
              (Tree.witness (77 / 192) false)
              (Tree.split
                (Tree.witness (19 / 48) false)
                (Tree.witness (192 / 113) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (71 / 192) false)
                (Tree.split
                  (Tree.witness (-43 / 96) true)
                  (Tree.witness (71 / 192) false)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (48 / 25) false)
                    (Tree.witness (-25 / 48) true))
                  (Tree.witness (73 / 192) false))
                (Tree.witness (32 / 19) false)))))
        (Tree.split
          (Tree.witness (12 / 7) false)
          (Tree.split
            (Tree.split
              (Tree.witness (19 / 64) false)
              (Tree.witness (192 / 119) false))
            (Tree.split
              (Tree.witness (29 / 96) false)
              (Tree.witness (192 / 119) false)))))))

private theorem cover4RLLRLL : Exterior false true true (⟨(0), (1 / 2), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false true true (⟨(0), (1 / 2), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 cover4RLLRLLTree (by decide +kernel)

private def cover4RLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (41 / 48) true)
      (Tree.split
        (Tree.split
          (Tree.witness (169 / 192) true)
          (Tree.witness (5 / 6) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (31 / 96) false)
              (Tree.split
                (Tree.witness (59 / 192) false)
                (Tree.witness (192 / 115) false)))
            (Tree.witness (79 / 96) true))
          (Tree.witness (31 / 96) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (173 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (3 / 8) false)
              (Tree.split
                (Tree.witness (5 / 12) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (27 / 32) true)
                    (Tree.witness (37 / 96) false))
                  (Tree.witness (25 / 64) false))))
            (Tree.witness (53 / 64) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (167 / 192) true)
              (Tree.witness (16 / 9) false))
            (Tree.witness (12 / 7) false))
          (Tree.split
            (Tree.witness (23 / 64) false)
            (Tree.witness (149 / 192) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 101) false)
          (Tree.split
            (Tree.split
              (Tree.witness (53 / 64) true)
              (Tree.witness (64 / 37) false))
            (Tree.split
              (Tree.witness (151 / 192) true)
              (Tree.witness (192 / 107) false))))
        (Tree.split
          (Tree.witness (192 / 109) false)
          (Tree.witness (149 / 192) true)))))

private theorem cover4RLLRLR : Exterior false true true (⟨(1 / 2), (1), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false true true (⟨(1 / 2), (1), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 cover4RLLRLRTree (by decide +kernel)


private theorem cover4RLLRL : Exterior false true true (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(0), (1 / 2), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(1 / 2), (1), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover4RLLRLL) (hr.symm ▸ cover4RLLRLR)

private def cover4RLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (55 / 192) false)
      (Tree.split
        (Tree.witness (1 / 3) false)
        (Tree.split
          (Tree.witness (-101 / 192) true)
          (Tree.witness (17 / 64) false))))
    (Tree.split
      (Tree.witness (5 / 16) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (67 / 192) false)
              (Tree.split
                (Tree.witness (1 / 3) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-53 / 96) true)
                    (Tree.witness (1 / 3) false))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-35 / 64) true)
                        (Tree.split
                          (Tree.witness (-25 / 48) true)
                          (Tree.split
                            (Tree.witness (-35 / 64) true)
                            (Tree.witness (151 / 192) true))))
                      (Tree.witness (-113 / 192) true))
                    (Tree.witness (31 / 96) false)))))
            (Tree.witness (-19 / 32) true))
          (Tree.witness (59 / 192) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (65 / 192) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-53 / 96) true)
                    (Tree.witness (29 / 96) false))
                  (Tree.witness (-13 / 24) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (21 / 64) false)
                  (Tree.split
                    (Tree.witness (-1 / 2) true)
                    (Tree.witness (19 / 64) false)))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (77 / 96) true)
                      (Tree.witness (-37 / 64) true))
                    (Tree.witness (21 / 64) false))
                  (Tree.split
                    (Tree.witness (-17 / 32) true)
                    (Tree.witness (67 / 96) true)))))
            (Tree.witness (-55 / 96) true))
          (Tree.witness (61 / 192) false)))))

private theorem cover4RLLRR : Exterior false true true (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false true true (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 cover4RLLRRTree (by decide +kernel)


private theorem cover4RLLR : Exterior false true true (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover4RLLRL) (hr.symm ▸ cover4RLLRR)


private theorem cover4RLL : Exterior false true true (⟨(0), (1), (-1), (0), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) 3 = (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) 3 = (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(0), (1), (-1), (0), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) 3 (hl.symm ▸ cover4RLLL) (hr.symm ▸ cover4RLLR)

public theorem cover4RLL_checked : Exterior false true true (⟨(0), (1), (-1), (0), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) := cover4RLL
private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-48 / 37) false))))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-48 / 37) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (-48 / 37) false))
                      (Tree.witness (25000000 / 5300587) true)))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (-48 / 37) false)
                  (Tree.witness (-1638027 / 6250000) true))))))
        (Tree.witness (-1638027 / 6250000) true))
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
                  (Tree.witness (-48 / 37) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-48 / 37) false)
                  (Tree.witness (-1638027 / 6250000) true))))))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-48 / 37) false)
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.witness (-192 / 149) false)
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-48 / 37) false))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-48 / 37) false)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (-48 / 37) false)
                  (Tree.split
                    (Tree.witness (-48 / 37) false)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (25000000 / 5300587) true))))))
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.witness (25000000 / 5300587) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-50000000 / 38852541) false))))
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.witness (25000000 / 5300587) true))))
      (Tree.split
        (Tree.witness (-48 / 37) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-17 / 64) true)
            (Tree.witness (192 / 41) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-48 / 37) false))
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-48 / 37) false)))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-95 / 256), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-95 / 256), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) 1 = (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) 1 = (⟨(-23 / 128), (-45 / 256), (-95 / 256), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRLLLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 41) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (192 / 41) true)))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-48 / 37) false)))
              (Tree.witness (192 / 41) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-59 / 96) true)))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-48 / 37) false))
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.witness (-48 / 37) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.split
                  (Tree.witness (-39 / 64) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-17 / 64) true)))
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRLLLLL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (19 / 32), (153 / 256), (35 / 128), (71 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (19 / 32), (153 / 256), (35 / 128), (71 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-17 / 64) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-17 / 64) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-39 / 64) true)))
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-39 / 64) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true)))))
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (-17 / 64) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-59 / 96) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-17 / 64) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRLLLLR : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (19 / 32), (153 / 256), (35 / 128), (71 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-89 / 512), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (19 / 32), (153 / 256), (35 / 128), (71 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRLLLL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (19 / 32), (153 / 256), (35 / 128), (71 / 256)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (19 / 32), (153 / 256), (35 / 128), (71 / 256)⟩ : Box) 0 = (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (19 / 32), (153 / 256), (35 / 128), (71 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (19 / 32), (153 / 256), (35 / 128), (71 / 256)⟩ : Box) 0 = (⟨(-89 / 512), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (19 / 32), (153 / 256), (35 / 128), (71 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (19 / 32), (153 / 256), (35 / 128), (71 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRLLLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRLLLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRLLLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (19 / 32), (153 / 256), (71 / 256), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (19 / 32), (153 / 256), (71 / 256), (9 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRLLL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (19 / 32), (153 / 256), (35 / 128), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (19 / 32), (153 / 256), (35 / 128), (9 / 32)⟩ : Box) 4 = (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (19 / 32), (153 / 256), (35 / 128), (71 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (19 / 32), (153 / 256), (35 / 128), (9 / 32)⟩ : Box) 4 = (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (19 / 32), (153 / 256), (71 / 256), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (19 / 32), (153 / 256), (35 / 128), (9 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRLLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRLLRLLLTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRLLRLLL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRLLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRLLRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-17 / 64) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (192 / 41) true)))
                (Tree.witness (-1638027 / 6250000) true)))))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.witness (-59 / 96) true))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (192 / 41) true))
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-59 / 96) true)))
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
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.witness (-59 / 96) true)
                        (Tree.split
                          (Tree.witness (-60607241 / 100000000) true)
                          (Tree.witness (-1638027 / 6250000) true)))))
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
                          (Tree.witness (-59 / 96) true)
                          (Tree.witness (-1638027 / 6250000) true))
                        (Tree.witness (-17 / 64) true))))
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-59 / 96) true))))
                (Tree.witness (-1638027 / 6250000) true))))))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRLLRLLRL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (67 / 128), (269 / 512), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (67 / 128), (269 / 512), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRLLRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRLLRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-48 / 37) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-48 / 37) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (-17 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-48 / 37) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-59 / 96) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-59 / 96) true))))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-48 / 37) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-48 / 37) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-59 / 96) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-48 / 37) false))))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRLLRLLRR : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (269 / 512), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (269 / 512), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRLLRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRLLRLLR : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) 2 = (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (67 / 128), (269 / 512), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) 2 = (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (269 / 512), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRLLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRLLRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRLLRLL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) 1 = (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) 1 = (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRLLRLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRLLRLRLTree : Tree :=
  (Tree.witness (-17 / 64) true)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRLLRLRL : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-3 / 8), (-191 / 512), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-89 / 512), (-11 / 64), (-3 / 8), (-191 / 512), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRLLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRLLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-17 / 64) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-59 / 96) true)))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-59 / 96) true)
                (Tree.witness (-1638027 / 6250000) true)))))
        (Tree.split
          (Tree.witness (-17 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-59 / 96) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-59 / 96) true))))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-17 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-59 / 96) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-59 / 96) true))
                  (Tree.witness (-59 / 96) true))
                (Tree.witness (-1638027 / 6250000) true)))))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-59 / 96) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (29 / 192) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))))))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRLLRLRRL : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-191 / 512), (-95 / 256), (67 / 128), (269 / 512), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-89 / 512), (-11 / 64), (-191 / 512), (-95 / 256), (67 / 128), (269 / 512), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRLLRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRLLRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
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
            (Tree.witness (-59 / 96) true))
          (Tree.witness (-59 / 96) true))
        (Tree.witness (-59 / 96) true))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-59 / 96) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-17 / 64) true))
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
                (Tree.witness (-17 / 64) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-59 / 96) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRLLRLRRR : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-191 / 512), (-95 / 256), (269 / 512), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-89 / 512), (-11 / 64), (-191 / 512), (-95 / 256), (269 / 512), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRLLRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRLLRLRR : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-191 / 512), (-95 / 256), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) := by
  have hl : left (⟨(-89 / 512), (-11 / 64), (-191 / 512), (-95 / 256), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) 2 = (⟨(-89 / 512), (-11 / 64), (-191 / 512), (-95 / 256), (67 / 128), (269 / 512), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-89 / 512), (-11 / 64), (-191 / 512), (-95 / 256), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) 2 = (⟨(-89 / 512), (-11 / 64), (-191 / 512), (-95 / 256), (269 / 512), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-89 / 512), (-11 / 64), (-191 / 512), (-95 / 256), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRLLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRLLRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRLLRLR : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) := by
  have hl : left (⟨(-89 / 512), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) 1 = (⟨(-89 / 512), (-11 / 64), (-3 / 8), (-191 / 512), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-89 / 512), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) 1 = (⟨(-89 / 512), (-11 / 64), (-191 / 512), (-95 / 256), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-89 / 512), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRLLRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) 0 = (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) 0 = (⟨(-89 / 512), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRLLRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRLLRRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRLLRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (71 / 256), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (71 / 256), (9 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRLLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) 4 = (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) 4 = (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (71 / 256), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRLL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) 3 = (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (19 / 32), (153 / 256), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) 3 = (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-192 / 149) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-48 / 37) false)))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-17 / 64) true)
                    (Tree.witness (-60607241 / 100000000) true)))))
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-17 / 64) true)
                    (Tree.witness (-59 / 96) true))))))
          (Tree.witness (-48 / 37) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-39 / 64) true)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-17 / 64) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (-39 / 64) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.witness (-13 / 48) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRLRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (135 / 256), (17 / 32), (19 / 32), (153 / 256), (35 / 128), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (135 / 256), (17 / 32), (19 / 32), (153 / 256), (35 / 128), (9 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 149) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-48 / 37) false))
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-48 / 37) false)))))
            (Tree.split
              (Tree.witness (-192 / 149) false)
              (Tree.witness (-17 / 64) true)))
          (Tree.witness (-50000000 / 38852541) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.split
                  (Tree.witness (-17 / 64) true)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-48 / 37) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-17 / 64) true)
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
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-59 / 96) true)))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-59 / 96) true)))))
          (Tree.witness (-59 / 96) true))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRLRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (135 / 256), (17 / 32), (153 / 256), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (135 / 256), (17 / 32), (153 / 256), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (135 / 256), (17 / 32), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (135 / 256), (17 / 32), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) 3 = (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (135 / 256), (17 / 32), (19 / 32), (153 / 256), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (135 / 256), (17 / 32), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) 3 = (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (135 / 256), (17 / 32), (153 / 256), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (135 / 256), (17 / 32), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) 2 = (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) 2 = (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (135 / 256), (17 / 32), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.witness (-59 / 96) true)))))
        (Tree.witness (25000000 / 5300587) true)))
    (Tree.witness (25000000 / 5300587) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRRLL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (19 / 32), (153 / 256), (35 / 128), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (19 / 32), (153 / 256), (35 / 128), (9 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRRLRLLLLTree : Tree :=
  (Tree.split
    (Tree.witness (192 / 41) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-48 / 37) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 41) true)
                      (Tree.witness (-48 / 37) false))
                    (Tree.witness (192 / 41) true)))
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.witness (-59 / 96) true))
                (Tree.witness (192 / 41) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 41) true)
                      (Tree.witness (-59 / 96) true))
                    (Tree.witness (-59 / 96) true))
                  (Tree.witness (-59 / 96) true))
                (Tree.witness (-17 / 64) true))))
          (Tree.witness (192 / 41) true)))
      (Tree.witness (-17 / 64) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRRLRLLLL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-189 / 512), (67 / 128), (269 / 512), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-189 / 512), (67 / 128), (269 / 512), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRRLRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRRLRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.witness (-48 / 37) false))
          (Tree.witness (192 / 41) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-59 / 96) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (192 / 41) true)))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.witness (192 / 41) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.witness (-17 / 64) true)))
          (Tree.witness (25000000 / 5300587) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.witness (192 / 41) true))
              (Tree.witness (-48 / 37) false))
            (Tree.witness (-48 / 37) false))
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.witness (-59 / 96) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-17 / 64) true)
                    (Tree.witness (-59 / 96) true))
                  (Tree.witness (-59 / 96) true)))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-17 / 64) true)
                    (Tree.split
                      (Tree.witness (192 / 41) true)
                      (Tree.witness (-59 / 96) true)))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-59 / 96) true))
                    (Tree.witness (-59 / 96) true)))))
            (Tree.witness (-59 / 96) true))
          (Tree.witness (-59 / 96) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (192 / 41) true))
        (Tree.split
          (Tree.witness (-17 / 64) true)
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.witness (-59 / 96) true)
                (Tree.witness (-1638027 / 6250000) true))))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRRLRLLLR : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-189 / 512), (269 / 512), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-189 / 512), (269 / 512), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRRLRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRRLRLLL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-189 / 512), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-189 / 512), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) 2 = (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-189 / 512), (67 / 128), (269 / 512), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-189 / 512), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) 2 = (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-189 / 512), (269 / 512), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-189 / 512), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRRLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRRLRLLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRRLRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.witness (-59 / 96) true)
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRRLRLLR : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-189 / 512), (-47 / 128), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-189 / 512), (-47 / 128), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRRLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRRLRLL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) 1 = (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-189 / 512), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) 1 = (⟨(-45 / 256), (-89 / 512), (-189 / 512), (-47 / 128), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRRLRLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRRLRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-59 / 96) true))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.witness (-59 / 96) true))
      (Tree.witness (192 / 41) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 41) true)
                      (Tree.witness (-59 / 96) true))
                    (Tree.witness (-59 / 96) true))
                  (Tree.witness (-59 / 96) true))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.witness (-59 / 96) true)))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (192 / 41) true))
                  (Tree.witness (-59 / 96) true)))))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-59 / 96) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (192 / 41) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (-17 / 64) true)
                  (Tree.witness (15679283 / 100000000) false))))
            (Tree.witness (-59 / 96) true))
          (Tree.witness (-59 / 96) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (192 / 41) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRRLRLRLL : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-95 / 256), (-189 / 512), (67 / 128), (269 / 512), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-89 / 512), (-11 / 64), (-95 / 256), (-189 / 512), (67 / 128), (269 / 512), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRRLRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRRLRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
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
          (Tree.witness (192 / 41) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.witness (-17 / 64) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.split
      (Tree.witness (-59 / 96) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-59 / 96) true)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.witness (-59 / 96) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-17 / 64) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (-17 / 64) true)
            (Tree.witness (-59 / 96) true))
          (Tree.witness (-59 / 96) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRRLRLRLR : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-95 / 256), (-189 / 512), (269 / 512), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-89 / 512), (-11 / 64), (-95 / 256), (-189 / 512), (269 / 512), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRRLRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRRLRLRL : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-95 / 256), (-189 / 512), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) := by
  have hl : left (⟨(-89 / 512), (-11 / 64), (-95 / 256), (-189 / 512), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) 2 = (⟨(-89 / 512), (-11 / 64), (-95 / 256), (-189 / 512), (67 / 128), (269 / 512), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-89 / 512), (-11 / 64), (-95 / 256), (-189 / 512), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) 2 = (⟨(-89 / 512), (-11 / 64), (-95 / 256), (-189 / 512), (269 / 512), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-89 / 512), (-11 / 64), (-95 / 256), (-189 / 512), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRRLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRRLRLRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRRLRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (192 / 41) true)
    (Tree.split
      (Tree.witness (-59 / 96) true)
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (192 / 41) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRRLRLRR : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-189 / 512), (-47 / 128), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-89 / 512), (-11 / 64), (-189 / 512), (-47 / 128), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRRLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRRLRLR : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) := by
  have hl : left (⟨(-89 / 512), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) 1 = (⟨(-89 / 512), (-11 / 64), (-95 / 256), (-189 / 512), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-89 / 512), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) 1 = (⟨(-89 / 512), (-11 / 64), (-189 / 512), (-47 / 128), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-89 / 512), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRRLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRRLRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) 0 = (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) 0 = (⟨(-89 / 512), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRRLRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRRLRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (71 / 256), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (71 / 256), (9 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRRLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) 4 = (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) 4 = (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (71 / 256), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) 3 = (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (19 / 32), (153 / 256), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) 3 = (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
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
                    (Tree.witness (192 / 41) true)
                    (Tree.witness (-59 / 96) true))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (-59 / 96) true))))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-17 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.split
                  (Tree.witness (-17 / 64) true)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-59 / 96) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRRRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (19 / 32), (153 / 256), (35 / 128), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (19 / 32), (153 / 256), (35 / 128), (9 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-48 / 37) false)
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
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.split
            (Tree.witness (-59 / 96) true)
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.witness (-48 / 37) false))
                  (Tree.witness (-48 / 37) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-59 / 96) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.split
                        (Tree.witness (-48 / 37) false)
                        (Tree.witness (-59 / 96) true))))
                  (Tree.witness (-60607241 / 100000000) true))))))
        (Tree.witness (-192 / 149) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-59 / 96) true)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.witness (-59 / 96) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRRRRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-17 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.split
        (Tree.witness (192 / 41) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (192 / 41) true))
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (25000000 / 5300587) true)))))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-59 / 96) true)))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-59 / 96) true)))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-17 / 64) true)
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-59 / 96) true)
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.witness (-59 / 96) true))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (-59 / 96) true))
            (Tree.witness (-17 / 64) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.witness (192 / 41) true))
              (Tree.witness (-59 / 96) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRRRRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (153 / 256), (77 / 128), (71 / 256), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (153 / 256), (77 / 128), (71 / 256), (9 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRRRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (153 / 256), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (153 / 256), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) 4 = (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (153 / 256), (77 / 128), (35 / 128), (71 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (153 / 256), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) 4 = (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (153 / 256), (77 / 128), (71 / 256), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (153 / 256), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) 3 = (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (19 / 32), (153 / 256), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) 3 = (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (153 / 256), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) 2 = (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) 2 = (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) 1 = (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) 1 = (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) 0 = (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) 0 = (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLRR)

public theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLR_checked : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLR

end CFM.Six.PhaseCover
