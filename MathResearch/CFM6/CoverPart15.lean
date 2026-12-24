module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover0RRRLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (37 / 64) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-1 / 16) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-7 / 192) false)
                  (Tree.witness (-1) true))
                (Tree.witness (-1) true)))
            (Tree.split
              (Tree.witness (107 / 192) false)
              (Tree.witness (-5 / 96) false))))
        (Tree.split
          (Tree.witness (-11 / 192) false)
          (Tree.witness (-1) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-15 / 32) true)
          (Tree.split
            (Tree.witness (-192 / 89) false)
            (Tree.witness (-27 / 64) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (113 / 192) false)
                (Tree.split
                  (Tree.witness (-5 / 64) false)
                  (Tree.split
                    (Tree.witness (-3 / 32) false)
                    (Tree.witness (109 / 192) false))))
              (Tree.witness (-15 / 32) true))
            (Tree.split
              (Tree.witness (9 / 16) false)
              (Tree.witness (-25 / 48) true)))
          (Tree.split
            (Tree.witness (-32 / 15) false)
            (Tree.split
              (Tree.witness (97 / 192) false)
              (Tree.witness (-16 / 7) false)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-1 / 12) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-7 / 16) true)
                    (Tree.witness (-192 / 91) false))
                  (Tree.witness (-192 / 89) false))
                (Tree.witness (-7 / 96) false))
              (Tree.split
                (Tree.witness (-83 / 192) true)
                (Tree.split
                  (Tree.witness (-11 / 24) true)
                  (Tree.witness (-192 / 85) false))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-29 / 64) true)
                  (Tree.witness (-7 / 96) false))
                (Tree.witness (-17 / 192) false))
              (Tree.witness (-23 / 48) true))))
        (Tree.split
          (Tree.witness (-3 / 32) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.witness (-192 / 85) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-7 / 96) false)
                  (Tree.witness (101 / 192) false))
                (Tree.witness (-3 / 32) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-49 / 96) true)
                    (Tree.witness (-50000000 / 18699419) false))
                  (Tree.split
                    (Tree.witness (-11 / 96) false)
                    (Tree.witness (-50000000 / 18699419) false)))
                (Tree.witness (-23 / 192) false))))))))

private theorem cover0RRRLLLLLL : Exterior true true true (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) :=
  check_sound true true true (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 cover0RRRLLLLLLTree (by decide +kernel)

private def cover0RRRLLLLLRTree : Tree :=
  (Tree.split
    (Tree.witness (109 / 192) false)
    (Tree.split
      (Tree.split
        (Tree.witness (-95 / 192) true)
        (Tree.split
          (Tree.witness (-1 / 2) true)
          (Tree.witness (47 / 96) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (-109 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-15 / 32) true)
                (Tree.witness (-5 / 48) false))
              (Tree.witness (-53 / 96) true))
            (Tree.witness (-107 / 192) true)))
        (Tree.split
          (Tree.witness (-25 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-17 / 192) false)
              (Tree.witness (-23 / 192) false))
            (Tree.split
              (Tree.witness (15 / 32) false)
              (Tree.witness (-37 / 64) true)))))))

private theorem cover0RRRLLLLLR : Exterior true true true (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) :=
  check_sound true true true (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 cover0RRRLLLLLRTree (by decide +kernel)


private theorem cover0RRRLLLLL : Exterior true true true (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover0RRRLLLLLL) (hr.symm ▸ cover0RRRLLLLLR)

private def cover0RRRLLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (107 / 192) false)
              (Tree.witness (-96 / 47) false))
            (Tree.witness (33 / 64) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.witness (-192 / 91) false))
            (Tree.witness (13 / 24) false)))
        (Tree.split
          (Tree.witness (13 / 24) false)
          (Tree.witness (-1) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.split
                (Tree.witness (17 / 32) false)
                (Tree.witness (-1) true))))
          (Tree.witness (-1) true))
        (Tree.witness (-1) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 23) false)
            (Tree.split
              (Tree.witness (31 / 64) false)
              (Tree.witness (-89 / 192) true)))
          (Tree.witness (-96 / 43) false))
        (Tree.witness (-24 / 11) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 185) true)
              (Tree.witness (-50000000 / 18699419) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-79 / 192) true)
                    (Tree.split
                      (Tree.witness (-16 / 15) true)
                      (Tree.witness (-5 / 12) true)))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 191) true)
                      (Tree.witness (31 / 64) false))
                    (Tree.witness (-192 / 187) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-13 / 192) false)
                    (Tree.witness (-96 / 91) true))
                  (Tree.witness (-1) true)))
              (Tree.split
                (Tree.witness (-83 / 192) true)
                (Tree.split
                  (Tree.witness (-11 / 24) true)
                  (Tree.witness (-96 / 41) false)))))
          (Tree.split
            (Tree.witness (-48 / 43) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 187) true)
                      (Tree.witness (31 / 64) false))
                    (Tree.witness (-96 / 89) true))
                  (Tree.witness (-192 / 191) true))
                (Tree.witness (-48 / 47) true))
              (Tree.witness (-64 / 27) false))))
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 187) true)
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.witness (-50000000 / 18699419) false)))
          (Tree.witness (-16 / 15) true)))))

private theorem cover0RRRLLLLRL : Exterior true true true (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (0)⟩ : Box) :=
  check_sound true true true (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 cover0RRRLLLLRLTree (by decide +kernel)

private def cover0RRRLLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (97 / 192) false)
      (Tree.split
        (Tree.split
          (Tree.witness (101 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-31 / 32) true)
              (Tree.split
                (Tree.witness (95 / 192) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (49 / 96) false)
                    (Tree.witness (-1) true))
                  (Tree.witness (-1) true))))
            (Tree.witness (1 / 2) false)))
        (Tree.witness (-63 / 64) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (11 / 24) false)
        (Tree.witness (11 / 24) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (31 / 64) false)
              (Tree.witness (-23 / 48) true))
            (Tree.witness (43 / 96) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15 / 32) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (47 / 96) false)
                    (Tree.split
                      (Tree.witness (-192 / 179) true)
                      (Tree.witness (89 / 192) false)))
                  (Tree.witness (-192 / 179) true)))
              (Tree.split
                (Tree.witness (-15 / 32) true)
                (Tree.split
                  (Tree.witness (-31 / 64) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 77) false)
                      (Tree.witness (-47 / 96) true))
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) false)
                      (Tree.witness (-89 / 192) true))))))
            (Tree.witness (85 / 192) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (31 / 64) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-95 / 192) true)
                    (Tree.witness (91 / 192) false))
                  (Tree.witness (91 / 192) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1 / 8) false)
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) false)
                      (Tree.witness (-11 / 96) false)))
                  (Tree.split
                    (Tree.witness (-1 / 8) false)
                    (Tree.witness (-192 / 175) true)))))
            (Tree.witness (29 / 64) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 185) true)
              (Tree.split
                (Tree.witness (-50000000 / 18699419) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) false)
                      (Tree.split
                        (Tree.witness (43 / 96) false)
                        (Tree.witness (-50000000 / 18699419) false)))
                    (Tree.witness (-32 / 29) true))
                  (Tree.witness (-64 / 61) true))))
            (Tree.witness (43 / 96) false))))))

private theorem cover0RRRLLLLRR : Exterior true true true (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (0)⟩ : Box) :=
  check_sound true true true (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 cover0RRRLLLLRRTree (by decide +kernel)


private theorem cover0RRRLLLLR : Exterior true true true (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover0RRRLLLLRL) (hr.symm ▸ cover0RRRLLLLRR)


private theorem cover0RRRLLLL : Exterior true true true (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover0RRRLLLLL) (hr.symm ▸ cover0RRRLLLLR)

private def cover0RRRLLLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (37 / 64) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (9 / 16) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 83) false)
                  (Tree.witness (19 / 32) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-31 / 64) true)
                    (Tree.witness (-50000000 / 18699419) false))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (55 / 96) false)
                        (Tree.witness (-50000000 / 18699419) false))
                      (Tree.witness (-91 / 192) true))
                    (Tree.witness (-50000000 / 18699419) false)))))
            (Tree.split
              (Tree.witness (25 / 48) false)
              (Tree.split
                (Tree.witness (109 / 192) false)
                (Tree.split
                  (Tree.witness (-95 / 192) true)
                  (Tree.witness (7 / 12) false)))))
          (Tree.split
            (Tree.witness (-96 / 43) false)
            (Tree.split
              (Tree.witness (47 / 96) false)
              (Tree.witness (-192 / 79) false))))
        (Tree.split
          (Tree.witness (59 / 96) false)
          (Tree.witness (13 / 24) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 61) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1 / 8) false)
                    (Tree.witness (-192 / 83) false))
                  (Tree.split
                    (Tree.witness (-23 / 192) false)
                    (Tree.witness (-16 / 15) true)))
                (Tree.witness (-1 / 8) false)))
            (Tree.witness (-19 / 192) false))
          (Tree.split
            (Tree.witness (-192 / 187) true)
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) false)
                      (Tree.witness (-1 / 8) false))
                    (Tree.witness (-50000000 / 18699419) false))
                  (Tree.witness (-96 / 85) true))
                (Tree.witness (-64 / 59) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 85) true)
            (Tree.split
              (Tree.witness (103 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-11 / 96) false)
                  (Tree.witness (35 / 64) false))
                (Tree.witness (-25 / 192) false))))
          (Tree.witness (-96 / 89) true)))))

private theorem cover0RRRLLLRLL : Exterior true true true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) :=
  check_sound true true true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 cover0RRRLLLRLLTree (by decide +kernel)

private def cover0RRRLLLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (101 / 192) false)
    (Tree.split
      (Tree.witness (103 / 192) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-1 / 8) false)
          (Tree.split
            (Tree.split
              (Tree.witness (47 / 96) false)
              (Tree.split
                (Tree.witness (1 / 2) false)
                (Tree.witness (-13 / 96) false)))
            (Tree.witness (89 / 192) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (-19 / 192) false)
            (Tree.witness (95 / 192) false))
          (Tree.witness (47 / 96) false)))))

private theorem cover0RRRLLLRLR : Exterior true true true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) :=
  check_sound true true true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 cover0RRRLLLRLRTree (by decide +kernel)


private theorem cover0RRRLLLRL : Exterior true true true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover0RRRLLLRLL) (hr.symm ▸ cover0RRRLLLRLR)

private def cover0RRRLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 41) false)
          (Tree.witness (-32 / 29) true))
        (Tree.witness (-48 / 47) true)))
    (Tree.split
      (Tree.witness (33 / 64) false)
      (Tree.split
        (Tree.witness (29 / 64) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.split
                  (Tree.witness (89 / 192) false)
                  (Tree.witness (-96 / 89) true)))
              (Tree.witness (43 / 96) false))
            (Tree.split
              (Tree.witness (-192 / 181) true)
              (Tree.witness (85 / 192) false)))
          (Tree.witness (89 / 192) false)))))

private theorem cover0RRRLLLRR : Exterior true true true (⟨(0), (1 / 2), (1 / 2), (1), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true true true (⟨(0), (1 / 2), (1 / 2), (1), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) 3 cover0RRRLLLRRTree (by decide +kernel)


private theorem cover0RRRLLLR : Exterior true true true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(0), (1 / 2), (1 / 2), (1), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover0RRRLLLRL) (hr.symm ▸ cover0RRRLLLRR)


private theorem cover0RRRLLL : Exterior true true true (⟨(0), (1 / 2), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(0), (1 / 2), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover0RRRLLLL) (hr.symm ▸ cover0RRRLLLR)

private def cover0RRRLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-5 / 96) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-11 / 96) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-17 / 192) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-91 / 192) true)
                      (Tree.split
                        (Tree.witness (-96 / 89) true)
                        (Tree.witness (-43 / 96) true)))
                    (Tree.witness (-5 / 48) false))
                  (Tree.witness (-7 / 64) false)))
              (Tree.witness (-5 / 48) false)))
          (Tree.witness (-3 / 32) false))
        (Tree.witness (-5 / 48) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-7 / 64) false)
            (Tree.split
              (Tree.witness (-5 / 64) false)
              (Tree.witness (13 / 24) false)))
          (Tree.split
            (Tree.witness (-23 / 192) false)
            (Tree.witness (-95 / 96) true)))
        (Tree.witness (-1 / 12) false))
      (Tree.witness (-11 / 96) false)))

private theorem cover0RRRLLRLL : Exterior true true true (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true true true (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 cover0RRRLLRLLTree (by decide +kernel)

private def cover0RRRLLRLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-1) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-16 / 15) true)
            (Tree.split
              (Tree.witness (-7 / 96) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-19 / 192) false)
                        (Tree.witness (-97 / 192) true))
                      (Tree.witness (-31 / 64) true))
                    (Tree.split
                      (Tree.witness (-96 / 89) true)
                      (Tree.witness (-43 / 96) true)))
                  (Tree.witness (-48 / 43) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-11 / 96) false)
                    (Tree.witness (-192 / 175) true))
                  (Tree.witness (-7 / 64) false)))))
          (Tree.witness (-32 / 29) true))
        (Tree.witness (-192 / 187) true))
      (Tree.witness (-96 / 85) true)))

private theorem cover0RRRLLRLRL : Exterior true true true (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (0)⟩ : Box) :=
  check_sound true true true (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 cover0RRRLLRLRLTree (by decide +kernel)

private def cover0RRRLLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1 / 12) false)
                  (Tree.witness (-1) true))
                (Tree.witness (-1) true))
              (Tree.witness (-1) true)))
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.split
              (Tree.witness (31 / 64) false)
              (Tree.witness (-181 / 192) true))))
        (Tree.witness (-1) true))
      (Tree.witness (-1) true))
    (Tree.witness (-1) true))

private theorem cover0RRRLLRLRRL : Exterior true true true (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true true true (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 cover0RRRLLRLRRLTree (by decide +kernel)

private def cover0RRRLLRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-17 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-47 / 96) true)
              (Tree.witness (-23 / 192) false))
            (Tree.witness (-23 / 192) false)))
        (Tree.split
          (Tree.witness (31 / 64) false)
          (Tree.split
            (Tree.witness (-17 / 32) true)
            (Tree.witness (-13 / 96) false))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-7 / 96) false)
                  (Tree.split
                    (Tree.witness (47 / 96) false)
                    (Tree.witness (23 / 48) false)))
                (Tree.witness (-12 / 11) true))
              (Tree.witness (-1) true))
            (Tree.witness (-5 / 64) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-85 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 59) true)
                  (Tree.witness (-11 / 96) false))
                (Tree.witness (-8 / 7) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-5 / 48) false)
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.split
                    (Tree.witness (-19 / 192) false)
                    (Tree.witness (-97 / 192) true))))
              (Tree.witness (-7 / 64) false))))
        (Tree.split
          (Tree.split
            (Tree.witness (89 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (47 / 96) false)
                    (Tree.witness (-5 / 48) false))
                  (Tree.witness (29 / 64) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.split
                      (Tree.witness (11 / 24) false)
                      (Tree.witness (-3 / 32) false)))
                  (Tree.witness (11 / 24) false)))
              (Tree.witness (-1) true)))
          (Tree.split
            (Tree.witness (85 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-47 / 96) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-47 / 96) true)
                      (Tree.witness (-11 / 96) false))
                    (Tree.witness (-103 / 192) true))
                  (Tree.witness (27 / 64) false)))
              (Tree.witness (-11 / 96) false))))))
    (Tree.split
      (Tree.split
        (Tree.witness (-19 / 192) false)
        (Tree.split
          (Tree.witness (31 / 64) false)
          (Tree.witness (-7 / 48) false)))
      (Tree.split
        (Tree.witness (-16 / 15) true)
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-25 / 192) false)
                (Tree.split
                  (Tree.witness (-48 / 43) true)
                  (Tree.witness (5 / 12) false)))
              (Tree.witness (29 / 64) false))
            (Tree.witness (-13 / 96) false))))))

private theorem cover0RRRLLRLRRRL : Exterior true true true (⟨(1 / 2), (3 / 4), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound true true true (⟨(1 / 2), (3 / 4), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 cover0RRRLLRLRRRLTree (by decide +kernel)

private def cover0RRRLLRLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-7 / 64) false)
      (Tree.split
        (Tree.witness (-3 / 32) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-7 / 64) false)
                  (Tree.witness (64 / 33) false))
                (Tree.witness (192 / 97) false))
              (Tree.witness (-1) true))
            (Tree.split
              (Tree.witness (192 / 95) false)
              (Tree.witness (-1) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 96) false)
                (Tree.split
                  (Tree.witness (-1 / 8) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (83 / 192) false)
                      (Tree.witness (-1 / 8) false))
                    (Tree.witness (-13 / 24) true))))
              (Tree.witness (-9 / 64) false))
            (Tree.witness (-13 / 96) false)))))
    (Tree.split
      (Tree.witness (-25 / 192) false)
      (Tree.witness (-192 / 167) true)))

private theorem cover0RRRLLRLRRRR : Exterior true true true (⟨(3 / 4), (1), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound true true true (⟨(3 / 4), (1), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 cover0RRRLLRLRRRRTree (by decide +kernel)


private theorem cover0RRRLLRLRRR : Exterior true true true (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 = (⟨(1 / 2), (3 / 4), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 = (⟨(3 / 4), (1), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 (hl.symm ▸ cover0RRRLLRLRRRL) (hr.symm ▸ cover0RRRLLRLRRRR)


private theorem cover0RRRLLRLRR : Exterior true true true (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover0RRRLLRLRRL) (hr.symm ▸ cover0RRRLLRLRRR)


private theorem cover0RRRLLRLR : Exterior true true true (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover0RRRLLRLRL) (hr.symm ▸ cover0RRRLLRLRR)


private theorem cover0RRRLLRL : Exterior true true true (⟨(1 / 2), (1), (0), (1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(1 / 2), (1), (0), (1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover0RRRLLRLL) (hr.symm ▸ cover0RRRLLRLR)

private def cover0RRRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-1) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-23 / 192) false)
              (Tree.witness (-192 / 187) true))
            (Tree.witness (-48 / 43) true))
          (Tree.witness (-96 / 85) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (9 / 16) false)
          (Tree.witness (-1) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-1 / 8) false)
            (Tree.split
              (Tree.witness (-7 / 48) false)
              (Tree.split
                (Tree.witness (-64 / 59) true)
                (Tree.witness (95 / 192) false))))
          (Tree.witness (-9 / 64) false))))
    (Tree.split
      (Tree.witness (-1) true)
      (Tree.split
        (Tree.witness (-1) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 63) true)
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (-7 / 48) false)))
              (Tree.witness (-1) true))
            (Tree.witness (-1) true))
          (Tree.witness (-1) true)))))

private theorem cover0RRRLLRR : Exterior true true true (⟨(1 / 2), (1), (1 / 2), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true true true (⟨(1 / 2), (1), (1 / 2), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 cover0RRRLLRRTree (by decide +kernel)


private theorem cover0RRRLLR : Exterior true true true (⟨(1 / 2), (1), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(1 / 2), (1), (0), (1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(1 / 2), (1), (1 / 2), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(1 / 2), (1), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover0RRRLLRL) (hr.symm ▸ cover0RRRLLRR)


private theorem cover0RRRLL : Exterior true true true (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(0), (1 / 2), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(1 / 2), (1), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover0RRRLLL) (hr.symm ▸ cover0RRRLLR)

public theorem cover0RRRLL_checked : Exterior true true true (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := cover0RRRLL
private def cover5LLRRRRRRRLRLLLLLLLLRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (-60607241 / 100000000) true)
    (Tree.witness (-50000000 / 38852541) false))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (9 / 16), (5 / 8), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (9 / 16), (5 / 8), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 3 cover5LLRRRRRRRLRLLLLLLLLRRRRTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLLLLLLRRRR_checked : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (9 / 16), (5 / 8), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) := cover5LLRRRRRRRLRLLLLLLLLRRRR
private def cover5LLRRRRRRRLRLLLLLRLLLTree : Tree :=
  (Tree.witness (-60607241 / 100000000) true)

private theorem cover5LLRRRRRRRLRLLLLLRLLL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (0), (1 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (0), (1 / 8)⟩ : Box) 0 cover5LLRRRRRRRLRLLLLLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLRLLRLLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-50000000 / 38852541) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-50000000 / 38852541) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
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
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (25000000 / 5300587) true)))
                    (Tree.witness (-32 / 25) false))
                  (Tree.witness (25000000 / 5300587) true)))))
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.split
          (Tree.witness (64 / 13) true)
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLLLRLLRLLLL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 8), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 8), (1 / 4)⟩ : Box) 4 cover5LLRRRRRRRLRLLLLLRLLRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLRLLRLLLRTree : Tree :=
  (Tree.split
    (Tree.witness (-50000000 / 38852541) false)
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
                      (Tree.split
                        (Tree.witness (-50000000 / 38852541) false)
                        (Tree.witness (25000000 / 5300587) true))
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
                              (Tree.witness (-50000000 / 38852541) false))
                            (Tree.witness (25000000 / 5300587) true)))))
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.split
                        (Tree.witness (-50000000 / 38852541) false)
                        (Tree.witness (25000000 / 5300587) true)))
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
                        (Tree.split
                          (Tree.witness (-50000000 / 38852541) false)
                          (Tree.split
                            (Tree.split
                              (Tree.split
                                (Tree.split
                                  (Tree.witness (15679283 / 100000000) false)
                                  (Tree.split
                                    (Tree.witness (25000000 / 5300587) true)
                                    (Tree.witness (15679283 / 100000000) false)))
                                (Tree.witness (15679283 / 100000000) false))
                              (Tree.witness (-50000000 / 38852541) false))
                            (Tree.split
                              (Tree.split
                                (Tree.witness (25000000 / 5300587) true)
                                (Tree.witness (15679283 / 100000000) false))
                              (Tree.witness (-50000000 / 38852541) false)))))
                      (Tree.witness (-192 / 149) false))
                    (Tree.witness (-50000000 / 38852541) false))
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
                    (Tree.witness (-50000000 / 38852541) false))))))
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.split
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
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.witness (25000000 / 5300587) true)))))
          (Tree.witness (-50000000 / 38852541) false)))))

private theorem cover5LLRRRRRRRLRLLLLLRLLRLLLR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 4 cover5LLRRRRRRRLRLLLLLRLLRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLRLLRLLL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 3 = (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 3 = (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLRLLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLRLLRLLLR)

private def cover5LLRRRRRRRLRLLLLLRLLRLLRTree : Tree :=
  (Tree.witness (-50000000 / 38852541) false)

private theorem cover5LLRRRRRRRLRLLLLLRLLRLLR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 3 cover5LLRRRRRRRLRLLLLLRLLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLRLLRLL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 2 = (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 2 = (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLRLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLRLLRLLR)

private def cover5LLRRRRRRRLRLLLLLRLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.witness (-61 / 96) true))))
    (Tree.witness (-50000000 / 38852541) false))

private theorem cover5LLRRRRRRRLRLLLLLRLLRLR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-5 / 16), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-5 / 16), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 2 cover5LLRRRRRRRLRLLLLLRLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLRLLRL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 1 = (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 1 = (⟨(-1 / 4), (-3 / 16), (-5 / 16), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLRLLRLR)

private def cover5LLRRRRRRRLRLLLLLRLLRRLLLTree : Tree :=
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
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (25000000 / 5300587) true)))
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLLLRLLRRLLL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 8), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 8), (1 / 4)⟩ : Box) 4 cover5LLRRRRRRRLRLLLLLRLLRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLRLLRRLLRTree : Tree :=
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
                              (Tree.witness (25000000 / 5300587) true)
                              (Tree.witness (-60607241 / 100000000) true))
                            (Tree.witness (25000000 / 5300587) true))
                          (Tree.witness (-60607241 / 100000000) true)))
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
                                (Tree.witness (-39 / 64) true)
                                (Tree.split
                                  (Tree.witness (15679283 / 100000000) false)
                                  (Tree.split
                                    (Tree.witness (-50000000 / 38852541) false)
                                    (Tree.witness (15679283 / 100000000) false)))))
                            (Tree.split
                              (Tree.witness (25000000 / 5300587) true)
                              (Tree.witness (-60607241 / 100000000) true)))
                          (Tree.split
                            (Tree.split
                              (Tree.witness (15679283 / 100000000) false)
                              (Tree.witness (-60607241 / 100000000) true))
                            (Tree.witness (-60607241 / 100000000) true)))))
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-50000000 / 38852541) false))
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
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.witness (15679283 / 100000000) false))))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLLLRLLRRLLR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 4 cover5LLRRRRRRRLRLLLLLRLLRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLRLLRRLL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 3 = (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 3 = (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLRLLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLRLLRRLLR)

private def cover5LLRRRRRRRLRLLLLLRLLRRLRTree : Tree :=
  (Tree.witness (-60607241 / 100000000) true)

private theorem cover5LLRRRRRRRLRLLLLLRLLRRLR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 3 cover5LLRRRRRRRLRLLLLLRLLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLRLLRRL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 2 = (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 2 = (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLRLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLRLLRRLR)

private def cover5LLRRRRRRRLRLLLLLRLLRRRTree : Tree :=
  (Tree.witness (-60607241 / 100000000) true)

private theorem cover5LLRRRRRRRLRLLLLLRLLRRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 2 cover5LLRRRRRRRLRLLLLLRLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLRLLRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 1 = (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 1 = (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLRLLRRR)


private theorem cover5LLRRRRRRRLRLLLLLRLLR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 0 = (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 0 = (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLRLLRR)


private theorem cover5LLRRRRRRRLRLLLLLRLL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (0), (1 / 4)⟩ : Box) 4 = (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (0), (1 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (0), (1 / 4)⟩ : Box) 4 = (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (0), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLRLLR)

private def cover5LLRRRRRRRLRLLLLLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-60607241 / 100000000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (-48 / 37) false)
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
                                  (Tree.witness (15679283 / 100000000) false)
                                  (Tree.witness (25000000 / 5300587) true))
                                (Tree.witness (15679283 / 100000000) false))
                              (Tree.witness (-50000000 / 38852541) false))
                            (Tree.split
                              (Tree.witness (25000000 / 5300587) true)
                              (Tree.witness (-50000000 / 38852541) false)))))
                      (Tree.witness (-64 / 49) false))
                    (Tree.witness (-50000000 / 38852541) false)))))
            (Tree.witness (-48 / 37) false))
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-50000000 / 38852541) false)
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.split
                          (Tree.witness (-48 / 37) false)
                          (Tree.witness (-125 / 192) true))))
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.witness (-2 / 3) true))))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.witness (-127 / 192) true)))))
          (Tree.witness (-50000000 / 38852541) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.witness (-2 / 3) true))))

private theorem cover5LLRRRRRRRLRLLLLLRLR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (0), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (0), (1 / 4)⟩ : Box) 4 cover5LLRRRRRRRLRLLLLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLRL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) 3 = (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) 3 = (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (0), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLRLR)

private def cover5LLRRRRRRRLRLLLLLRRTree : Tree :=
  (Tree.witness (-50000000 / 38852541) false)

private theorem cover5LLRRRRRRRLRLLLLLRR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) 3 cover5LLRRRRRRRLRLLLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) 2 = (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) 2 = (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLRR)

public theorem cover5LLRRRRRRRLRLLLLLR_checked : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) := cover5LLRRRRRRRLRLLLLLR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRLLLLLLTree : Tree :=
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
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRLLLLLL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-389 / 1024), (33 / 64), (529 / 1024), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-389 / 1024), (33 / 64), (529 / 1024), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRLLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRLLLLLRTree : Tree :=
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
                (Tree.witness (-192 / 149) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (5 / 32) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (192 / 41) true)
                            (Tree.split
                              (Tree.witness (-1638027 / 6250000) true)
                              (Tree.witness (-39 / 64) true)))
                          (Tree.witness (-1638027 / 6250000) true))
                        (Tree.split
                          (Tree.witness (5 / 32) false)
                          (Tree.witness (-1638027 / 6250000) true)))))
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (5 / 32) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (-1638027 / 6250000) true))
                        (Tree.witness (15679283 / 100000000) false))))))
              (Tree.witness (5 / 32) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-39 / 64) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 149) false)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-39 / 64) true)
                          (Tree.witness (-1638027 / 6250000) true))
                        (Tree.witness (-192 / 149) false))
                      (Tree.witness (-50000000 / 38852541) false)))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-60607241 / 100000000) true)
                          (Tree.witness (-1638027 / 6250000) true))
                        (Tree.witness (5 / 32) false))
                      (Tree.witness (-39 / 64) true))
                    (Tree.witness (-39 / 64) true))))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.witness (5 / 32) false))))))
        (Tree.split
          (Tree.witness (5 / 32) false)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (-39 / 64) true)
              (Tree.witness (15679283 / 100000000) false)))))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRLLLLLR : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-389 / 1024), (529 / 1024), (265 / 512), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-389 / 1024), (529 / 1024), (265 / 512), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRLLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRLLLLL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-389 / 1024), (33 / 64), (265 / 512), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-389 / 1024), (33 / 64), (265 / 512), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) 2 = (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-389 / 1024), (33 / 64), (529 / 1024), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-389 / 1024), (33 / 64), (265 / 512), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) 2 = (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-389 / 1024), (529 / 1024), (265 / 512), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-389 / 1024), (33 / 64), (265 / 512), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRLLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRLLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (192 / 41) true))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRLLLLRL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-389 / 1024), (-97 / 256), (33 / 64), (529 / 1024), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-181 / 1024), (-389 / 1024), (-97 / 256), (33 / 64), (529 / 1024), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRLLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRLLLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-39 / 64) true)
            (Tree.witness (192 / 41) true))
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
                (Tree.witness (192 / 41) true))
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-39 / 64) true)
                    (Tree.witness (-192 / 149) false))
                  (Tree.witness (-50000000 / 38852541) false))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-192 / 149) false)
              (Tree.witness (-39 / 64) true)))))
      (Tree.split
        (Tree.witness (192 / 41) true)
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRLLLLRRLL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-389 / 1024), (-97 / 256), (529 / 1024), (265 / 512), (75 / 128), (601 / 1024), (67 / 256), (269 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-181 / 1024), (-389 / 1024), (-97 / 256), (529 / 1024), (265 / 512), (75 / 128), (601 / 1024), (67 / 256), (269 / 1024)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRLLLLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRLLLLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 41) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-1638027 / 6250000) true))))
                (Tree.witness (192 / 41) true)))
            (Tree.witness (-1638027 / 6250000) true))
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
                      (Tree.witness (-39 / 64) true)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.split
                      (Tree.witness (-39 / 64) true)
                      (Tree.witness (-1638027 / 6250000) true))))
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.split
                    (Tree.witness (-39 / 64) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-1638027 / 6250000) true))))))
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.witness (192 / 41) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-39 / 64) true))
                (Tree.witness (-39 / 64) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-39 / 64) true)
                    (Tree.witness (5 / 32) false)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-39 / 64) true)
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (192 / 41) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRLLLLRRLR : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-389 / 1024), (-97 / 256), (529 / 1024), (265 / 512), (75 / 128), (601 / 1024), (269 / 1024), (135 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-181 / 1024), (-389 / 1024), (-97 / 256), (529 / 1024), (265 / 512), (75 / 128), (601 / 1024), (269 / 1024), (135 / 512)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRLLLLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRLLLLRRL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-389 / 1024), (-97 / 256), (529 / 1024), (265 / 512), (75 / 128), (601 / 1024), (67 / 256), (135 / 512)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-181 / 1024), (-389 / 1024), (-97 / 256), (529 / 1024), (265 / 512), (75 / 128), (601 / 1024), (67 / 256), (135 / 512)⟩ : Box) 4 = (⟨(-91 / 512), (-181 / 1024), (-389 / 1024), (-97 / 256), (529 / 1024), (265 / 512), (75 / 128), (601 / 1024), (67 / 256), (269 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-181 / 1024), (-389 / 1024), (-97 / 256), (529 / 1024), (265 / 512), (75 / 128), (601 / 1024), (67 / 256), (135 / 512)⟩ : Box) 4 = (⟨(-91 / 512), (-181 / 1024), (-389 / 1024), (-97 / 256), (529 / 1024), (265 / 512), (75 / 128), (601 / 1024), (269 / 1024), (135 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-181 / 1024), (-389 / 1024), (-97 / 256), (529 / 1024), (265 / 512), (75 / 128), (601 / 1024), (67 / 256), (135 / 512)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRLLLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRLLLLRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRLLLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (5 / 32) false)
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (-39 / 64) true)
            (Tree.witness (15679283 / 100000000) false))))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 41) true)
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.witness (-192 / 149) false)))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (5 / 32) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (15679283 / 100000000) false)))))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-192 / 149) false)))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.witness (-39 / 64) true))
                  (Tree.witness (192 / 41) true)))
              (Tree.witness (192 / 41) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-192 / 149) false))
                  (Tree.witness (192 / 41) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (192 / 41) true)))))))
      (Tree.split
        (Tree.split
          (Tree.witness (5 / 32) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.witness (-39 / 64) true)
                      (Tree.witness (15679283 / 100000000) false)))
                  (Tree.witness (192 / 41) true))))
            (Tree.witness (5 / 32) false))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRLLLLRRR : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-389 / 1024), (-97 / 256), (529 / 1024), (265 / 512), (601 / 1024), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-181 / 1024), (-389 / 1024), (-97 / 256), (529 / 1024), (265 / 512), (601 / 1024), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRLLLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRLLLLRR : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-389 / 1024), (-97 / 256), (529 / 1024), (265 / 512), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-181 / 1024), (-389 / 1024), (-97 / 256), (529 / 1024), (265 / 512), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) 3 = (⟨(-91 / 512), (-181 / 1024), (-389 / 1024), (-97 / 256), (529 / 1024), (265 / 512), (75 / 128), (601 / 1024), (67 / 256), (135 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-181 / 1024), (-389 / 1024), (-97 / 256), (529 / 1024), (265 / 512), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) 3 = (⟨(-91 / 512), (-181 / 1024), (-389 / 1024), (-97 / 256), (529 / 1024), (265 / 512), (601 / 1024), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-181 / 1024), (-389 / 1024), (-97 / 256), (529 / 1024), (265 / 512), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRLLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRLLLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRLLLLR : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-389 / 1024), (-97 / 256), (33 / 64), (265 / 512), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-181 / 1024), (-389 / 1024), (-97 / 256), (33 / 64), (265 / 512), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) 2 = (⟨(-91 / 512), (-181 / 1024), (-389 / 1024), (-97 / 256), (33 / 64), (529 / 1024), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-181 / 1024), (-389 / 1024), (-97 / 256), (33 / 64), (265 / 512), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) 2 = (⟨(-91 / 512), (-181 / 1024), (-389 / 1024), (-97 / 256), (529 / 1024), (265 / 512), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-181 / 1024), (-389 / 1024), (-97 / 256), (33 / 64), (265 / 512), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRLLLL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) 1 = (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-389 / 1024), (33 / 64), (265 / 512), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) 1 = (⟨(-91 / 512), (-181 / 1024), (-389 / 1024), (-97 / 256), (33 / 64), (265 / 512), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRLLLRTree : Tree :=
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
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (5 / 32) false))))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (15679283 / 100000000) false)))
    (Tree.split
      (Tree.witness (5 / 32) false)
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
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-39 / 64) true)))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.witness (-39 / 64) true)))
            (Tree.witness (5 / 32) false)))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRLLLR : Exterior false true false (⟨(-181 / 1024), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-181 / 1024), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRLLL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) 0 = (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) 0 = (⟨(-181 / 1024), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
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
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.split
                      (Tree.witness (-39 / 64) true)
                      (Tree.witness (-1638027 / 6250000) true))))))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.witness (15679283 / 100000000) false)))))
            (Tree.witness (-1638027 / 6250000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRLLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (75 / 128), (301 / 512), (135 / 512), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (75 / 128), (301 / 512), (135 / 512), (17 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRLL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (75 / 128), (301 / 512), (67 / 256), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (75 / 128), (301 / 512), (67 / 256), (17 / 64)⟩ : Box) 4 = (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (75 / 128), (301 / 512), (67 / 256), (17 / 64)⟩ : Box) 4 = (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (75 / 128), (301 / 512), (135 / 512), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (75 / 128), (301 / 512), (67 / 256), (17 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRLRTree : Tree :=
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
                            (Tree.witness (192 / 41) true))
                          (Tree.witness (15679283 / 100000000) false)))
                      (Tree.witness (15679283 / 100000000) false))))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false))))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (301 / 512), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (301 / 512), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 3 = (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (75 / 128), (301 / 512), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 3 = (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (301 / 512), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRLR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRL_checked : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRL
private def cover5LLRRRRRRRLRLLRRLRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 73) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (-64 / 49) false)
                    (Tree.split
                      (Tree.witness (-25 / 96) true)
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-48 / 37) false)))))
                (Tree.witness (-192 / 145) false))
              (Tree.witness (-50000000 / 38852541) false)))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-64 / 49) false))))
        (Tree.split
          (Tree.witness (-49 / 192) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 145) false)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (-96 / 73) false))))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-1638027 / 6250000) true))))))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.witness (-192 / 145) false))

private theorem cover5LLRRRRRRRLRLLRRLRLLLLL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) 2 cover5LLRRRRRRRLRLLRRLRLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRLRLLLLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 49) false)
            (Tree.split
              (Tree.witness (-96 / 73) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 43) true)
                  (Tree.witness (-64 / 49) false))
                (Tree.witness (192 / 41) true))))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (-96 / 73) false)
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (-48 / 37) false))
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (-96 / 73) false)
            (Tree.witness (192 / 41) true)))
        (Tree.witness (-64 / 49) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (32 / 7) true))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-192 / 145) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (25000000 / 5300587) true))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 49) false)
            (Tree.split
              (Tree.witness (-96 / 73) false)
              (Tree.split
                (Tree.witness (-4 / 3) false)
                (Tree.witness (192 / 41) true))))
          (Tree.witness (-192 / 143) false)))))

private theorem cover5LLRRRRRRRLRLLRRLRLLLLRLLL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (3 / 4), (13 / 16), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (3 / 4), (13 / 16), (1 / 4), (5 / 16)⟩ : Box) 0 cover5LLRRRRRRRLRLLRRLRLLLLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRLRLLLLRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (32 / 7) true)
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 59) false)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (32 / 7) true)))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 73) false)
          (Tree.witness (48 / 11) true))
        (Tree.split
          (Tree.witness (-96 / 73) false)
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.witness (192 / 43) true))

private theorem cover5LLRRRRRRRLRLLRRLRLLLLRLLRL : Exterior false true false (⟨(-1 / 4), (-7 / 32), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (3 / 4), (13 / 16), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-7 / 32), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (3 / 4), (13 / 16), (5 / 16), (3 / 8)⟩ : Box) 1 cover5LLRRRRRRRLRLLRRLRLLLLRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRLRLLLLRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 43) true)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (192 / 41) true)))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (192 / 43) true))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-4 / 3) false)
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.witness (-64 / 49) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (9 / 64) false)
                    (Tree.witness (192 / 43) true))
                  (Tree.witness (7 / 48) false))
                (Tree.witness (-192 / 145) false))
              (Tree.split
                (Tree.witness (192 / 43) true)
                (Tree.witness (-4 / 3) false))))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (32 / 7) true))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (192 / 43) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (-4 / 3) false)
            (Tree.split
              (Tree.witness (9 / 64) false)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-192 / 145) false))))
          (Tree.split
            (Tree.witness (-25 / 96) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (48 / 11) true)
                  (Tree.witness (-1638027 / 6250000) true))))))))
    (Tree.split
      (Tree.witness (192 / 41) true)
      (Tree.split
        (Tree.witness (32 / 7) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.witness (-96 / 73) false))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.witness (9 / 64) false)
                (Tree.witness (-4 / 3) false))
              (Tree.witness (32 / 7) true)))
          (Tree.witness (32 / 7) true)))))

private theorem cover5LLRRRRRRRLRLLRRLRLLLLRLLRR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (3 / 4), (13 / 16), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-3 / 16), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (3 / 4), (13 / 16), (5 / 16), (3 / 8)⟩ : Box) 1 cover5LLRRRRRRRLRLLRRLRLLLLRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRLRLLLLRLLR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (3 / 4), (13 / 16), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (3 / 4), (13 / 16), (5 / 16), (3 / 8)⟩ : Box) 0 = (⟨(-1 / 4), (-7 / 32), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (3 / 4), (13 / 16), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (3 / 4), (13 / 16), (5 / 16), (3 / 8)⟩ : Box) 0 = (⟨(-7 / 32), (-3 / 16), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (3 / 4), (13 / 16), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (3 / 4), (13 / 16), (5 / 16), (3 / 8)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLLLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLLLRLLRR)


private theorem cover5LLRRRRRRRLRLLRRLRLLLLRLL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (3 / 4), (13 / 16), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (3 / 4), (13 / 16), (1 / 4), (3 / 8)⟩ : Box) 4 = (⟨(-1 / 4), (-3 / 16), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (3 / 4), (13 / 16), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (3 / 4), (13 / 16), (1 / 4), (3 / 8)⟩ : Box) 4 = (⟨(-1 / 4), (-3 / 16), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (3 / 4), (13 / 16), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (3 / 4), (13 / 16), (1 / 4), (3 / 8)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLLLRLLR)

private def cover5LLRRRRRRRLRLLRRLRLLLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-48 / 37) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-4 / 3) false)
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-64 / 49) false)))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-49 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 73) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-1 / 4) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 59) false)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 145) false)
              (Tree.witness (192 / 43) true))
            (Tree.split
              (Tree.witness (-192 / 145) false)
              (Tree.witness (192 / 121) false)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-1 / 4) true)
          (Tree.split
            (Tree.split
              (Tree.witness (9 / 64) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (32 / 7) true))
            (Tree.witness (9 / 64) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 143) false)
                  (Tree.witness (48 / 11) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.split
                (Tree.witness (48 / 11) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 43) true)
                    (Tree.split
                      (Tree.witness (48 / 11) true)
                      (Tree.witness (9 / 64) false)))
                  (Tree.witness (32 / 7) true))))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (48 / 11) true))
                (Tree.witness (13 / 96) false))))))))

private theorem cover5LLRRRRRRRLRLLRRLRLLLLRLR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (13 / 16), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (13 / 16), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) 4 cover5LLRRRRRRRLRLLRRLRLLLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRLRLLLLRL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) 3 = (⟨(-1 / 4), (-3 / 16), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (3 / 4), (13 / 16), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) 3 = (⟨(-1 / 4), (-3 / 16), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (13 / 16), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLLLRLR)

private def cover5LLRRRRRRRLRLLRRLRLLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-48 / 37) false)
      (Tree.split
        (Tree.witness (-96 / 73) false)
        (Tree.split
          (Tree.witness (-192 / 143) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 73) false)
                (Tree.witness (192 / 43) true))
              (Tree.split
                (Tree.witness (-96 / 73) false)
                (Tree.split
                  (Tree.witness (-4 / 3) false)
                  (Tree.split
                    (Tree.witness (-192 / 143) false)
                    (Tree.witness (192 / 43) true)))))
            (Tree.witness (-64 / 49) false)))))
    (Tree.witness (-96 / 71) false))

private theorem cover5LLRRRRRRRLRLLRRLRLLLLRR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) 3 cover5LLRRRRRRRLRLLRRLRLLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRLRLLLLR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-5 / 16), (-1 / 4), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-5 / 16), (-1 / 4), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) 2 = (⟨(-1 / 4), (-3 / 16), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-5 / 16), (-1 / 4), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) 2 = (⟨(-1 / 4), (-3 / 16), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-5 / 16), (-1 / 4), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLLLRR)


private theorem cover5LLRRRRRRRLRLLRRLRLLLL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) 1 = (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) 1 = (⟨(-1 / 4), (-3 / 16), (-5 / 16), (-1 / 4), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLLLR)

private def cover5LLRRRRRRRLRLLRRLRLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-25 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.witness (9 / 64) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (9 / 64) false))))
        (Tree.witness (15679283 / 100000000) false)))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLRRLRLLLRLL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) 3 cover5LLRRRRRRRLRLLRRLRLLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRLRLLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-64 / 49) false)
      (Tree.witness (15679283 / 100000000) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-4 / 3) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.witness (-96 / 73) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 73) false)
                (Tree.witness (13 / 96) false))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-192 / 145) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.split
                        (Tree.witness (13 / 96) false)
                        (Tree.witness (-1638027 / 6250000) true)))))))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-96 / 73) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (13 / 96) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-13 / 48) true))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (25 / 192) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (25 / 192) false))))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.witness (25 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (25 / 192) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.witness (-96 / 73) false))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (13 / 96) false)
                        (Tree.split
                          (Tree.witness (-53 / 192) true)
                          (Tree.split
                            (Tree.witness (-1638027 / 6250000) true)
                            (Tree.split
                              (Tree.witness (-1638027 / 6250000) true)
                              (Tree.witness (-192 / 145) false)))))
                      (Tree.witness (13 / 96) false))
                    (Tree.witness (-96 / 73) false)))
                (Tree.witness (13 / 96) false)))
            (Tree.witness (25 / 192) false))))))

private theorem cover5LLRRRRRRRLRLLRRLRLLLRLRL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (1 / 4), (3 / 8)⟩ : Box) 4 cover5LLRRRRRRRLRLLRRLRLLLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRLRLLLRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (15679283 / 100000000) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-96 / 73) false))
        (Tree.split
          (Tree.witness (13 / 96) false)
          (Tree.witness (-192 / 145) false)))
      (Tree.witness (15679283 / 100000000) false)))

private theorem cover5LLRRRRRRRLRLLRRLRLLLRLRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) 4 cover5LLRRRRRRRLRLLRRLRLLLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRLRLLLRLR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) 3 = (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) 3 = (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLLRLRR)


private theorem cover5LLRRRRRRRLRLLRRLRLLLRL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) 2 = (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) 2 = (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLLRLR)

private def cover5LLRRRRRRRLRLLRRLRLLLRRLLTree : Tree :=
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
                (Tree.witness (13 / 96) false)))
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
                        (Tree.split
                          (Tree.split
                            (Tree.witness (9 / 64) false)
                            (Tree.split
                              (Tree.witness (9 / 64) false)
                              (Tree.witness (-96 / 73) false)))
                          (Tree.witness (15679283 / 100000000) false)))
                      (Tree.witness (15679283 / 100000000) false)))
                  (Tree.split
                    (Tree.witness (9 / 64) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (192 / 43) true))
                      (Tree.witness (13 / 96) false))))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (48 / 11) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (13 / 96) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (-1638027 / 6250000) true)))
                  (Tree.split
                    (Tree.witness (192 / 43) true)
                    (Tree.split
                      (Tree.witness (192 / 43) true)
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (48 / 11) true)))))))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (13 / 96) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (13 / 96) false))))
                (Tree.witness (25 / 192) false)))))
        (Tree.split
          (Tree.witness (192 / 43) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 43) true)
                (Tree.witness (9 / 64) false))
              (Tree.witness (32 / 7) true))
            (Tree.split
              (Tree.witness (13 / 96) false)
              (Tree.split
                (Tree.witness (192 / 43) true)
                (Tree.split
                  (Tree.witness (13 / 96) false)
                  (Tree.witness (32 / 7) true)))))))
      (Tree.split
        (Tree.witness (25 / 192) false)
        (Tree.split
          (Tree.witness (1 / 8) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (192 / 43) true)
                (Tree.witness (1 / 8) false)))
            (Tree.witness (15679283 / 100000000) false))))))

private theorem cover5LLRRRRRRRLRLLRRLRLLLRRLL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (3 / 4), (13 / 16), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (3 / 4), (13 / 16), (1 / 4), (3 / 8)⟩ : Box) 4 cover5LLRRRRRRRLRLLRRLRLLLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRLRLLLRRLRTree : Tree :=
  (Tree.witness (13 / 96) false)

private theorem cover5LLRRRRRRRLRLLRRLRLLLRRLR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (13 / 16), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (13 / 16), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) 4 cover5LLRRRRRRRLRLLRRLRLLLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRLRLLLRRL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) 3 = (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (3 / 4), (13 / 16), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) 3 = (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (13 / 16), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLLRRLR)

private def cover5LLRRRRRRRLRLLRRLRLLLRRRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-192 / 145) false)
    (Tree.witness (-131 / 192) true))

private theorem cover5LLRRRRRRRLRLLRRLRLLLRRRLL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (1 / 4), (5 / 16)⟩ : Box) 0 cover5LLRRRRRRRLRLLRRLRLLLRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRLRLLLRRRLRLLLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-192 / 145) false)
    (Tree.split
      (Tree.witness (9 / 64) false)
      (Tree.split
        (Tree.witness (13 / 96) false)
        (Tree.witness (-96 / 73) false))))

private theorem cover5LLRRRRRRRLRLLRRLRLLLRRRLRLLLLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (25 / 32), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (25 / 32), (5 / 16), (11 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLRRLRLLLRRRLRLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRLRLLLRRRLRLLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 145) false)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 145) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-192 / 143) false))
                (Tree.witness (-192 / 145) false))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (-4 / 3) false)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.witness (-192 / 145) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-4 / 3) false)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 43) true)
                (Tree.witness (-192 / 145) false))
              (Tree.witness (192 / 43) true)))
          (Tree.witness (192 / 43) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-4 / 3) false)
            (Tree.split
              (Tree.witness (-192 / 143) false)
              (Tree.split
                (Tree.witness (192 / 43) true)
                (Tree.witness (-192 / 145) false))))
          (Tree.split
            (Tree.witness (48 / 11) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (192 / 43) true)))))
      (Tree.witness (-4 / 3) false)))

private theorem cover5LLRRRRRRRLRLLRRLRLLLRRRLRLLLLRL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (25 / 32), (11 / 32), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (25 / 32), (11 / 32), (3 / 8)⟩ : Box) 1 cover5LLRRRRRRRLRLLRRLRLLLRRRLRLLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRLRLLLRRRLRLLLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-4 / 3) false))
            (Tree.split
              (Tree.witness (9 / 64) false)
              (Tree.witness (-4 / 3) false)))
          (Tree.witness (25 / 192) false))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.witness (25 / 192) false)
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-4 / 3) false)
        (Tree.split
          (Tree.witness (-192 / 143) false)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-4 / 3) false)
                    (Tree.witness (9 / 64) false))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-13 / 48) true))
              (Tree.witness (-192 / 143) false)))))
      (Tree.split
        (Tree.witness (-4 / 3) false)
        (Tree.split
          (Tree.witness (-17 / 64) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-4 / 3) false)))))))

private theorem cover5LLRRRRRRRLRLLRRLRLLLRRRLRLLLLRRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-5 / 16), (-19 / 64), (9 / 16), (19 / 32), (3 / 4), (25 / 32), (11 / 32), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-5 / 16), (-19 / 64), (9 / 16), (19 / 32), (3 / 4), (25 / 32), (11 / 32), (3 / 8)⟩ : Box) 2 cover5LLRRRRRRRLRLLRRLRLLLRRRLRLLLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRLRLLLRRRLRLLLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 11) true)
              (Tree.witness (-192 / 143) false))
            (Tree.witness (192 / 43) true))
          (Tree.witness (13 / 96) false))
        (Tree.split
          (Tree.witness (48 / 11) true)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 43) true)
              (Tree.split
                (Tree.witness (192 / 43) true)
                (Tree.split
                  (Tree.witness (13 / 96) false)
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.witness (192 / 43) true))))
      (Tree.split
        (Tree.witness (13 / 96) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-17 / 64) true)
            (Tree.witness (192 / 43) true))
          (Tree.witness (9 / 64) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 143) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 11) true)
                (Tree.witness (-96 / 71) false))
              (Tree.witness (-192 / 145) false))
            (Tree.witness (48 / 11) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 143) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (13 / 96) false)
                        (Tree.witness (-4 / 3) false))
                      (Tree.witness (48 / 11) true)))
                  (Tree.witness (48 / 11) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 143) false)
                    (Tree.witness (13 / 96) false))
                  (Tree.split
                    (Tree.witness (-13 / 48) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (48 / 11) true)))))
              (Tree.witness (-192 / 143) false))
            (Tree.split
              (Tree.witness (48 / 11) true)
              (Tree.split
                (Tree.witness (48 / 11) true)
                (Tree.witness (-96 / 71) false))))))
      (Tree.split
        (Tree.witness (-4 / 3) false)
        (Tree.split
          (Tree.witness (-96 / 71) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (13 / 96) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (13 / 96) false))
              (Tree.witness (-192 / 143) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (13 / 96) false)
                  (Tree.witness (48 / 11) true))
                (Tree.witness (13 / 96) false))
              (Tree.witness (-192 / 143) false)))))))

private theorem cover5LLRRRRRRRLRLLRRLRLLLRRRLRLLLLRRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-19 / 64), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (25 / 32), (11 / 32), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-19 / 64), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (25 / 32), (11 / 32), (3 / 8)⟩ : Box) 2 cover5LLRRRRRRRLRLLRRLRLLLRRRLRLLLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRLRLLLRRRLRLLLLRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (25 / 32), (11 / 32), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (25 / 32), (11 / 32), (3 / 8)⟩ : Box) 1 = (⟨(-11 / 64), (-5 / 32), (-5 / 16), (-19 / 64), (9 / 16), (19 / 32), (3 / 4), (25 / 32), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (25 / 32), (11 / 32), (3 / 8)⟩ : Box) 1 = (⟨(-11 / 64), (-5 / 32), (-19 / 64), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (25 / 32), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (25 / 32), (11 / 32), (3 / 8)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLLRRRLRLLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLLRRRLRLLLLRRR)


private theorem cover5LLRRRRRRRLRLLRRLRLLLRRRLRLLLLR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (25 / 32), (11 / 32), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (25 / 32), (11 / 32), (3 / 8)⟩ : Box) 0 = (⟨(-3 / 16), (-11 / 64), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (25 / 32), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (25 / 32), (11 / 32), (3 / 8)⟩ : Box) 0 = (⟨(-11 / 64), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (25 / 32), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (25 / 32), (11 / 32), (3 / 8)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLLRRRLRLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLLRRRLRLLLLRR)


private theorem cover5LLRRRRRRRLRLLRRLRLLLRRRLRLLLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (25 / 32), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (25 / 32), (5 / 16), (3 / 8)⟩ : Box) 4 = (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (25 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (25 / 32), (5 / 16), (3 / 8)⟩ : Box) 4 = (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (25 / 32), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (25 / 32), (5 / 16), (3 / 8)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLLRRRLRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLLRRRLRLLLLR)

private def cover5LLRRRRRRRLRLLRRLRLLLRRRLRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-192 / 145) false)
      (Tree.witness (15679283 / 100000000) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (-192 / 145) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 143) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (48 / 11) true))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (48 / 11) true))))
            (Tree.split
              (Tree.witness (25 / 192) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-4 / 3) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (25 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (25 / 192) false)))
        (Tree.split
          (Tree.witness (13 / 96) false)
          (Tree.split
            (Tree.split
              (Tree.witness (25 / 192) false)
              (Tree.split
                (Tree.witness (-192 / 143) false)
                (Tree.witness (13 / 96) false)))
            (Tree.witness (25 / 192) false))))))

private theorem cover5LLRRRRRRRLRLLRRLRLLLRRRLRLLLR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (25 / 32), (13 / 16), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (25 / 32), (13 / 16), (5 / 16), (3 / 8)⟩ : Box) 4 cover5LLRRRRRRRLRLLRRLRLLLRRRLRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRLRLLLRRRLRLLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (13 / 16), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (13 / 16), (5 / 16), (3 / 8)⟩ : Box) 3 = (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (25 / 32), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (13 / 16), (5 / 16), (3 / 8)⟩ : Box) 3 = (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (25 / 32), (13 / 16), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (13 / 16), (5 / 16), (3 / 8)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLLRRRLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLLRRRLRLLLR)

private def cover5LLRRRRRRRLRLLRRLRLLLRRRLRLLRTree : Tree :=
  (Tree.witness (-192 / 145) false)

private theorem cover5LLRRRRRRRLRLLRRLRLLLRRRLRLLR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (3 / 4), (13 / 16), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (3 / 4), (13 / 16), (5 / 16), (3 / 8)⟩ : Box) 3 cover5LLRRRRRRRLRLLRRLRLLLRRRLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRLRLLLRRRLRLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (5 / 16), (3 / 8)⟩ : Box) 2 = (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (13 / 16), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (5 / 16), (3 / 8)⟩ : Box) 2 = (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (3 / 4), (13 / 16), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (5 / 16), (3 / 8)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLLRRRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLLRRRLRLLR)

private def cover5LLRRRRRRRLRLLRRLRLLLRRRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-4 / 3) false)
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.witness (-2 / 3) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (48 / 11) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-43 / 64) true))
            (Tree.witness (-65 / 96) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 43) true)
              (Tree.witness (-192 / 143) false))
            (Tree.witness (32 / 7) true))
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 11) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-4 / 3) false)
                    (Tree.witness (-127 / 192) true))
                  (Tree.witness (192 / 43) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-4 / 3) false)
                    (Tree.split
                      (Tree.witness (13 / 96) false)
                      (Tree.witness (-43 / 64) true)))
                  (Tree.split
                    (Tree.witness (48 / 11) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (192 / 43) true)
                        (Tree.witness (-96 / 71) false))
                      (Tree.witness (192 / 43) true))))))
            (Tree.witness (192 / 43) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (-4 / 3) false)
          (Tree.witness (25 / 192) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 11) true)
                (Tree.split
                  (Tree.witness (9 / 64) false)
                  (Tree.witness (48 / 11) true)))
              (Tree.witness (-4 / 3) false))
            (Tree.witness (48 / 11) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (25 / 192) false)
                  (Tree.witness (48 / 11) true))
                (Tree.witness (25 / 192) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (9 / 64) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-96 / 71) false)
                      (Tree.witness (48 / 11) true))
                    (Tree.split
                      (Tree.witness (13 / 96) false)
                      (Tree.witness (48 / 11) true))))
                (Tree.split
                  (Tree.witness (1 / 8) false)
                  (Tree.split
                    (Tree.witness (-96 / 71) false)
                    (Tree.witness (1 / 8) false)))))
            (Tree.split
              (Tree.witness (192 / 43) true)
              (Tree.split
                (Tree.witness (48 / 11) true)
                (Tree.split
                  (Tree.witness (25 / 192) false)
                  (Tree.witness (48 / 11) true))))))))
    (Tree.witness (-96 / 71) false))

private theorem cover5LLRRRRRRRLRLLRRLRLLLRRRLRLR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-9 / 32), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-9 / 32), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (5 / 16), (3 / 8)⟩ : Box) 2 cover5LLRRRRRRRLRLLRRLRLLLRRRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRLRLLLRRRLRL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (5 / 16), (3 / 8)⟩ : Box) 1 = (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (5 / 16), (3 / 8)⟩ : Box) 1 = (⟨(-3 / 16), (-5 / 32), (-9 / 32), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (5 / 16), (3 / 8)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLLRRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLLRRRLRLR)

private def cover5LLRRRRRRRLRLLRRLRLLLRRRLRRLLLLTree : Tree :=
  (Tree.witness (15679283 / 100000000) false)

private theorem cover5LLRRRRRRRLRLLRRLRLLLRRRLRRLLLL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (25 / 32), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (25 / 32), (5 / 16), (11 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLRRLRLLLRRRLRRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRLRLLLRRRLRRLLLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (13 / 96) false)
    (Tree.split
      (Tree.split
        (Tree.witness (25 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-13 / 48) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (25 / 192) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (25 / 192) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (13 / 96) false)
                  (Tree.witness (-13 / 48) true))
                (Tree.witness (9 / 64) false))))
          (Tree.witness (25 / 192) false)))
      (Tree.witness (25 / 192) false)))

private theorem cover5LLRRRRRRRLRLLRRLRLLLRRRLRRLLLRLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (9 / 16), (19 / 32), (3 / 4), (25 / 32), (11 / 32), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (9 / 16), (19 / 32), (3 / 4), (25 / 32), (11 / 32), (3 / 8)⟩ : Box) 2 cover5LLRRRRRRRLRLLRRLRLLLRRRLRRLLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRLRLLLRRRLRRLLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (25 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.witness (9 / 64) false)
            (Tree.witness (192 / 43) true))
          (Tree.witness (25 / 192) false)))
      (Tree.witness (25 / 192) false))
    (Tree.split
      (Tree.split
        (Tree.witness (13 / 96) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (13 / 96) false)
                  (Tree.split
                    (Tree.witness (48 / 11) true)
                    (Tree.witness (13 / 96) false)))
                (Tree.witness (13 / 96) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 143) false)
                    (Tree.witness (-125 / 192) true))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-192 / 143) false)
                            (Tree.witness (-1638027 / 6250000) true))
                          (Tree.split
                            (Tree.witness (13 / 96) false)
                            (Tree.witness (-1638027 / 6250000) true)))
                        (Tree.witness (-192 / 143) false))
                      (Tree.split
                        (Tree.witness (48 / 11) true)
                        (Tree.witness (-192 / 143) false)))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (9 / 64) false)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-125 / 192) true)
                            (Tree.split
                              (Tree.witness (-13 / 48) true)
                              (Tree.witness (13 / 96) false)))
                          (Tree.witness (13 / 96) false)))
                      (Tree.split
                        (Tree.witness (64 / 15) true)
                        (Tree.split
                          (Tree.witness (-31 / 48) true)
                          (Tree.split
                            (Tree.witness (-127 / 192) true)
                            (Tree.split
                              (Tree.witness (-96 / 71) false)
                              (Tree.witness (-125 / 192) true))))))))
                (Tree.split
                  (Tree.witness (25 / 192) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-13 / 48) true)
                        (Tree.witness (-4 / 3) false))
                      (Tree.split
                        (Tree.witness (9 / 64) false)
                        (Tree.witness (-192 / 143) false)))
                    (Tree.witness (13 / 96) false)))))
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 11) true)
                (Tree.split
                  (Tree.witness (25 / 192) false)
                  (Tree.witness (48 / 11) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-127 / 192) true)
                  (Tree.witness (48 / 11) true))
                (Tree.split
                  (Tree.witness (-21 / 32) true)
                  (Tree.split
                    (Tree.witness (64 / 15) true)
                    (Tree.witness (13 / 96) false))))))
          (Tree.split
            (Tree.witness (13 / 96) false)
            (Tree.split
              (Tree.witness (25 / 192) false)
              (Tree.witness (-21 / 32) true)))))
      (Tree.witness (13 / 96) false)))

private theorem cover5LLRRRRRRRLRLLRRLRLLLRRRLRRLLLRLR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (25 / 32), (11 / 32), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (25 / 32), (11 / 32), (3 / 8)⟩ : Box) 2 cover5LLRRRRRRRLRLLRRLRLLLRRRLRRLLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRLRLLLRRRLRRLLLRL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (25 / 32), (11 / 32), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (25 / 32), (11 / 32), (3 / 8)⟩ : Box) 1 = (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (9 / 16), (19 / 32), (3 / 4), (25 / 32), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (25 / 32), (11 / 32), (3 / 8)⟩ : Box) 1 = (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (25 / 32), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (25 / 32), (11 / 32), (3 / 8)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLLRRRLRRLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLLRRRLRRLLLRLR)

private def cover5LLRRRRRRRLRLLRRLRLLLRRRLRRLLLRRTree : Tree :=
  (Tree.witness (1 / 8) false)

private theorem cover5LLRRRRRRRLRLLRRLRLLLRRRLRRLLLRR : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (25 / 32), (11 / 32), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-9 / 64), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (25 / 32), (11 / 32), (3 / 8)⟩ : Box) 1 cover5LLRRRRRRRLRLLRRLRLLLRRRLRRLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRLRLLLRRRLRRLLLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (25 / 32), (11 / 32), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (25 / 32), (11 / 32), (3 / 8)⟩ : Box) 0 = (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (25 / 32), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (25 / 32), (11 / 32), (3 / 8)⟩ : Box) 0 = (⟨(-9 / 64), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (25 / 32), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (25 / 32), (11 / 32), (3 / 8)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLLRRRLRRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLLRRRLRRLLLRR)


private theorem cover5LLRRRRRRRLRLLRRLRLLLRRRLRRLLL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (25 / 32), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (25 / 32), (5 / 16), (3 / 8)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (25 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (25 / 32), (5 / 16), (3 / 8)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (25 / 32), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (25 / 32), (5 / 16), (3 / 8)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLLRRRLRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLLRRRLRRLLLR)

private def cover5LLRRRRRRRLRLLRRLRLLLRRRLRRLLRTree : Tree :=
  (Tree.witness (1 / 8) false)

private theorem cover5LLRRRRRRRLRLLRRLRLLLRRRLRRLLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (25 / 32), (13 / 16), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (25 / 32), (13 / 16), (5 / 16), (3 / 8)⟩ : Box) 4 cover5LLRRRRRRRLRLLRRLRLLLRRRLRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRLRLLLRRRLRRLL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (13 / 16), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (13 / 16), (5 / 16), (3 / 8)⟩ : Box) 3 = (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (25 / 32), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (13 / 16), (5 / 16), (3 / 8)⟩ : Box) 3 = (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (25 / 32), (13 / 16), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (13 / 16), (5 / 16), (3 / 8)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLLRRRLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLLRRRLRRLLR)

private def cover5LLRRRRRRRLRLLRRLRLLLRRRLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-43 / 64) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 145) false)
                (Tree.split
                  (Tree.witness (-4 / 3) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (13 / 96) false)
                      (Tree.witness (-4 / 3) false))
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-127 / 192) true)
                          (Tree.split
                            (Tree.split
                              (Tree.witness (13 / 96) false)
                              (Tree.split
                                (Tree.witness (13 / 96) false)
                                (Tree.witness (-21 / 32) true)))
                            (Tree.witness (-31 / 48) true)))
                        (Tree.witness (25 / 192) false))
                      (Tree.witness (-125 / 192) true)))))
              (Tree.split
                (Tree.witness (25 / 192) false)
                (Tree.split
                  (Tree.witness (-4 / 3) false)
                  (Tree.witness (25 / 192) false))))
            (Tree.witness (-192 / 145) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-43 / 64) true)
                (Tree.split
                  (Tree.witness (-192 / 143) false)
                  (Tree.witness (-21 / 32) true)))
              (Tree.split
                (Tree.witness (-2 / 3) true)
                (Tree.split
                  (Tree.witness (-192 / 143) false)
                  (Tree.witness (13 / 96) false))))
            (Tree.witness (-127 / 192) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (25 / 192) false)
            (Tree.witness (-2 / 3) true))
          (Tree.witness (-2 / 3) true))))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.split
          (Tree.witness (9 / 64) false)
          (Tree.split
            (Tree.witness (25 / 192) false)
            (Tree.witness (-192 / 145) false)))
        (Tree.witness (23 / 192) false))))

private theorem cover5LLRRRRRRRLRLLRRLRLLLRRRLRRLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (3 / 4), (13 / 16), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (3 / 4), (13 / 16), (5 / 16), (3 / 8)⟩ : Box) 3 cover5LLRRRRRRRLRLLRRLRLLLRRRLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRLRLLLRRRLRRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (5 / 16), (3 / 8)⟩ : Box) 2 = (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (13 / 16), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (5 / 16), (3 / 8)⟩ : Box) 2 = (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (3 / 4), (13 / 16), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (5 / 16), (3 / 8)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLLRRRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLLRRRLRRLR)

private def cover5LLRRRRRRRLRLLRRLRLLLRRRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-65 / 96) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 11) true)
                (Tree.witness (25 / 192) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-43 / 64) true)
                  (Tree.split
                    (Tree.witness (48 / 11) true)
                    (Tree.witness (-127 / 192) true)))
                (Tree.split
                  (Tree.witness (-43 / 64) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (13 / 96) false)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-43 / 64) true)
                            (Tree.witness (48 / 11) true))
                          (Tree.witness (25 / 192) false)))
                      (Tree.witness (48 / 11) true))
                    (Tree.witness (25 / 192) false)))))
            (Tree.witness (48 / 11) true))
          (Tree.split
            (Tree.witness (25 / 192) false)
            (Tree.witness (-65 / 96) true))))
      (Tree.witness (13 / 96) false))
    (Tree.split
      (Tree.witness (-2 / 3) true)
      (Tree.split
        (Tree.witness (-67 / 96) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-21 / 32) true)
                (Tree.witness (1 / 8) false))
              (Tree.witness (-65 / 96) true))
            (Tree.witness (-131 / 192) true))
          (Tree.witness (-131 / 192) true)))))

private theorem cover5LLRRRRRRRLRLLRRLRLLLRRRLRRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (5 / 16), (3 / 8)⟩ : Box) 2 cover5LLRRRRRRRLRLLRRLRLLLRRRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRLRLLLRRRLRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (5 / 16), (3 / 8)⟩ : Box) 1 = (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (5 / 16), (3 / 8)⟩ : Box) 1 = (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (5 / 16), (3 / 8)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLLRRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLLRRRLRRR)


private theorem cover5LLRRRRRRRLRLLRRLRLLLRRRLR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (5 / 16), (3 / 8)⟩ : Box) 0 = (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (5 / 16), (3 / 8)⟩ : Box) 0 = (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (5 / 16), (3 / 8)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLLRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLLRRRLRR)


private theorem cover5LLRRRRRRRLRLLRRLRLLLRRRL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (1 / 4), (3 / 8)⟩ : Box) 4 = (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (1 / 4), (3 / 8)⟩ : Box) 4 = (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (1 / 4), (3 / 8)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLLRRRLR)

private def cover5LLRRRRRRRLRLLRRLRLLLRRRRTree : Tree :=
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
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (13 / 96) false)
                    (Tree.witness (-192 / 145) false)))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-192 / 145) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (9 / 64) false)
                    (Tree.witness (-4 / 3) false))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (48 / 11) true)
                      (Tree.witness (25 / 192) false))
                    (Tree.witness (-192 / 143) false)))
                (Tree.witness (25 / 192) false)))
            (Tree.witness (25 / 192) false))
          (Tree.witness (-4 / 3) false)))
      (Tree.witness (1 / 8) false)))

private theorem cover5LLRRRRRRRLRLLRRLRLLLRRRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) 4 cover5LLRRRRRRRLRLLRRLRLLLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRLRLLLRRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) 3 = (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) 3 = (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLLRRRR)


private theorem cover5LLRRRRRRRLRLLRRLRLLLRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) 2 = (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) 2 = (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLLRRR)


private theorem cover5LLRRRRRRRLRLLRRLRLLLR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) 1 = (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) 1 = (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLLRR)


private theorem cover5LLRRRRRRRLRLLRRLRLLL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) 0 = (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) 0 = (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLLR)

public theorem cover5LLRRRRRRRLRLLRRLRLLL_checked : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) := cover5LLRRRRRRRLRLLRRLRLLL

end CFM.Six.PhaseCover
