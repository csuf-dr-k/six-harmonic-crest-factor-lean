module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover0LRLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-13 / 32) true)
          (Tree.split
            (Tree.witness (-73 / 192) true)
            (Tree.witness (25 / 96) true)))
        (Tree.witness (-37 / 96) true))
      (Tree.witness (-41 / 96) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-29 / 64) true)
            (Tree.split
              (Tree.witness (-43 / 96) true)
              (Tree.witness (48 / 29) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (23 / 96) true)
                  (Tree.witness (-41 / 96) true))
                (Tree.witness (-85 / 192) true))
              (Tree.witness (48 / 29) false))
            (Tree.split
              (Tree.witness (11 / 48) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (23 / 96) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (12 / 7) false)
                      (Tree.witness (23 / 96) true))
                    (Tree.witness (43 / 192) true)))
                (Tree.split
                  (Tree.witness (7 / 32) true)
                  (Tree.split
                    (Tree.witness (-47 / 96) true)
                    (Tree.witness (5 / 24) true)))))))
        (Tree.split
          (Tree.witness (-91 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-85 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-15 / 32) true)
                    (Tree.split
                      (Tree.witness (192 / 115) false)
                      (Tree.split
                        (Tree.witness (-43 / 96) true)
                        (Tree.witness (192 / 113) false))))
                  (Tree.witness (-89 / 192) true))
                (Tree.witness (-91 / 192) true)))
            (Tree.split
              (Tree.witness (-41 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-23 / 48) true)
                    (Tree.witness (119 / 192) false))
                  (Tree.witness (-15 / 32) true))
                (Tree.witness (-31 / 64) true))))))
      (Tree.witness (-15 / 32) true)))

private theorem cover0LRLLLLLL : Exterior true true true (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true true true (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 cover0LRLLLLLLTree (by decide +kernel)

private def cover0LRLLLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (41 / 64) false)
              (Tree.witness (-19 / 48) true))
            (Tree.split
              (Tree.witness (25 / 96) true)
              (Tree.witness (-27 / 64) true)))
          (Tree.witness (121 / 192) false))
        (Tree.witness (15 / 64) true))
      (Tree.witness (43 / 64) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-85 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-13 / 32) true)
                  (Tree.split
                    (Tree.witness (-79 / 192) true)
                    (Tree.witness (-32 / 5) true)))
                (Tree.split
                  (Tree.witness (-41 / 96) true)
                  (Tree.split
                    (Tree.witness (-83 / 192) true)
                    (Tree.split
                      (Tree.witness (-192 / 31) true)
                      (Tree.witness (-13 / 32) true)))))
              (Tree.witness (-41 / 96) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-7 / 16) true)
                  (Tree.witness (13 / 64) true))
                (Tree.witness (-41 / 96) true))
              (Tree.witness (-15 / 32) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15 / 64) true)
                (Tree.witness (-19 / 48) true))
              (Tree.witness (-83 / 192) true))
            (Tree.witness (-19 / 48) true))
          (Tree.split
            (Tree.split
              (Tree.witness (7 / 32) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 11) true)
                  (Tree.witness (5 / 24) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-29 / 64) true)
                    (Tree.witness (-96 / 13) true))
                  (Tree.witness (17 / 24) false))))
            (Tree.split
              (Tree.witness (37 / 192) true)
              (Tree.split
                (Tree.witness (13 / 64) true)
                (Tree.split
                  (Tree.witness (-11 / 24) true)
                  (Tree.witness (3 / 16) true)))))))
      (Tree.split
        (Tree.witness (-5 / 12) true)
        (Tree.split
          (Tree.witness (-27 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (121 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-85 / 192) true)
                  (Tree.witness (133 / 192) false))
                (Tree.witness (-83 / 192) true)))
            (Tree.split
              (Tree.witness (115 / 192) false)
              (Tree.witness (-43 / 96) true)))))))

private theorem cover0LRLLLLLRL : Exterior true true true (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) :=
  check_sound true true true (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 cover0LRLLLLLRLTree (by decide +kernel)

private def cover0LRLLLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (29 / 48) false)
              (Tree.witness (-29 / 64) true))
            (Tree.split
              (Tree.split
                (Tree.witness (16 / 9) false)
                (Tree.split
                  (Tree.witness (-47 / 96) true)
                  (Tree.split
                    (Tree.witness (-23 / 48) true)
                    (Tree.witness (23 / 96) true))))
              (Tree.witness (-23 / 48) true)))
          (Tree.witness (55 / 96) false))
        (Tree.witness (41 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-29 / 64) true)
          (Tree.witness (35 / 64) false))
        (Tree.split
          (Tree.split
            (Tree.witness (15 / 64) true)
            (Tree.split
              (Tree.witness (9 / 16) false)
              (Tree.split
                (Tree.witness (7 / 32) true)
                (Tree.witness (-47 / 96) true))))
          (Tree.witness (13 / 24) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-95 / 192) true)
          (Tree.split
            (Tree.witness (-7 / 16) true)
            (Tree.split
              (Tree.split
                (Tree.witness (35 / 192) true)
                (Tree.witness (-1 / 2) true))
              (Tree.witness (-103 / 192) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (-85 / 192) true)
            (Tree.split
              (Tree.witness (35 / 192) true)
              (Tree.witness (-101 / 192) true)))
          (Tree.witness (17 / 96) true)))
      (Tree.split
        (Tree.witness (-31 / 64) true)
        (Tree.split
          (Tree.witness (-31 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (19 / 96) true)
              (Tree.witness (-47 / 96) true))
            (Tree.split
              (Tree.witness (35 / 192) true)
              (Tree.witness (-17 / 32) true)))))))

private theorem cover0LRLLLLLRR : Exterior true true true (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) :=
  check_sound true true true (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 cover0LRLLLLLRRTree (by decide +kernel)


private theorem cover0LRLLLLLR : Exterior true true true (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover0LRLLLLLRL) (hr.symm ▸ cover0LRLLLLLRR)


private theorem cover0LRLLLLL : Exterior true true true (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover0LRLLLLLL) (hr.symm ▸ cover0LRLLLLLR)

private def cover0LRLLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (47 / 192) true)
        (Tree.witness (127 / 192) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-13 / 32) true)
            (Tree.split
              (Tree.witness (37 / 48) false)
              (Tree.witness (-77 / 192) true)))
          (Tree.witness (7 / 8) false))
        (Tree.witness (-25 / 64) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (43 / 192) true)
              (Tree.split
                (Tree.witness (47 / 192) true)
                (Tree.witness (43 / 192) true)))
            (Tree.witness (5 / 24) true))
          (Tree.witness (5 / 24) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (19 / 32) false)
                (Tree.witness (-83 / 192) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (47 / 192) true)
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.witness (39 / 64) false))
                    (Tree.witness (19 / 32) false))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (7 / 12) false))
                    (Tree.witness (55 / 96) false)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-85 / 192) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-83 / 192) true)
                        (Tree.witness (96 / 23) true))
                      (Tree.witness (13 / 64) true)))
                  (Tree.witness (-85 / 192) true))))
            (Tree.split
              (Tree.witness (11 / 48) true)
              (Tree.split
                (Tree.witness (37 / 64) false)
                (Tree.split
                  (Tree.witness (13 / 64) true)
                  (Tree.witness (19 / 32) false)))))
          (Tree.split
            (Tree.split
              (Tree.witness (11 / 48) true)
              (Tree.split
                (Tree.witness (109 / 192) false)
                (Tree.split
                  (Tree.witness (13 / 64) true)
                  (Tree.witness (55 / 96) false))))
            (Tree.witness (41 / 192) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-85 / 192) true)
              (Tree.witness (16 / 11) false))
            (Tree.split
              (Tree.witness (-41 / 96) true)
              (Tree.witness (35 / 192) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (3 / 16) true)
                (Tree.witness (-29 / 64) true))
              (Tree.witness (17 / 96) true))
            (Tree.witness (11 / 64) true)))
        (Tree.split
          (Tree.witness (-89 / 192) true)
          (Tree.split
            (Tree.witness (-41 / 96) true)
            (Tree.split
              (Tree.witness (-83 / 192) true)
              (Tree.split
                (Tree.witness (17 / 96) true)
                (Tree.witness (-1 / 2) true))))))))

private theorem cover0LRLLLLRL : Exterior true true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 cover0LRLLLLRLTree (by decide +kernel)

private def cover0LRLLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (15 / 64) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (139 / 192) false)
              (Tree.witness (13 / 64) true))
            (Tree.witness (37 / 192) true))
          (Tree.witness (19 / 96) true))
        (Tree.witness (47 / 64) false)))
    (Tree.split
      (Tree.witness (5 / 24) true)
      (Tree.split
        (Tree.witness (11 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-27 / 64) true)
              (Tree.witness (17 / 96) true))
            (Tree.witness (1 / 6) true))
          (Tree.witness (11 / 64) true)))))

private theorem cover0LRLLLLRR : Exterior true true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 cover0LRLLLLRRTree (by decide +kernel)


private theorem cover0LRLLLLR : Exterior true true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover0LRLLLLRL) (hr.symm ▸ cover0LRLLLLRR)


private theorem cover0LRLLLL : Exterior true true true (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover0LRLLLLL) (hr.symm ▸ cover0LRLLLLR)

private def cover0LRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-41 / 96) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (121 / 192) false)
            (Tree.split
              (Tree.witness (-5 / 12) true)
              (Tree.witness (5 / 8) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-89 / 192) true)
              (Tree.split
                (Tree.witness (-89 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (115 / 192) false)
                    (Tree.witness (-89 / 192) true))
                  (Tree.witness (-7 / 16) true))))
            (Tree.witness (-29 / 64) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (55 / 96) false)
            (Tree.split
              (Tree.witness (-49 / 96) true)
              (Tree.witness (107 / 192) false)))
          (Tree.witness (-23 / 48) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (41 / 64) false)
            (Tree.witness (-25 / 64) true))
          (Tree.witness (-41 / 96) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-7 / 16) true)
                  (Tree.split
                    (Tree.witness (113 / 192) false)
                    (Tree.witness (-91 / 192) true)))
                (Tree.witness (109 / 192) false))
              (Tree.witness (9 / 16) false))
            (Tree.split
              (Tree.witness (-15 / 32) true)
              (Tree.witness (9 / 16) false)))
          (Tree.witness (-15 / 32) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (37 / 64) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-27 / 64) true)
                (Tree.witness (121 / 192) false))
              (Tree.witness (121 / 192) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-11 / 24) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (109 / 192) false)
                    (Tree.witness (-11 / 24) true))
                  (Tree.witness (-41 / 96) true)))
              (Tree.witness (2 / 3) false))))
        (Tree.split
          (Tree.witness (13 / 24) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-23 / 48) true)
                (Tree.witness (9 / 16) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-85 / 192) true)
                  (Tree.split
                    (Tree.witness (3 / 16) true)
                    (Tree.witness (-17 / 32) true)))
                (Tree.witness (3 / 16) true)))
            (Tree.split
              (Tree.witness (-23 / 48) true)
              (Tree.split
                (Tree.witness (-47 / 96) true)
                (Tree.witness (33 / 64) false))))))))

private theorem cover0LRLLLR : Exterior true true true (⟨(-1 / 2), (0), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true true true (⟨(-1 / 2), (0), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 cover0LRLLLRTree (by decide +kernel)


private theorem cover0LRLLL : Exterior true true true (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(-1 / 2), (0), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover0LRLLLL) (hr.symm ▸ cover0LRLLLR)

private def cover0LRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-31 / 64) true)
          (Tree.witness (169 / 192) false))
        (Tree.witness (-101 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-31 / 64) true)
              (Tree.split
                (Tree.witness (-23 / 48) true)
                (Tree.split
                  (Tree.witness (-192 / 17) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-95 / 192) true)
                        (Tree.split
                          (Tree.witness (-95 / 192) true)
                          (Tree.witness (-64 / 5) true)))
                      (Tree.witness (-31 / 64) true))
                    (Tree.witness (-33 / 64) true)))))
            (Tree.witness (-89 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-107 / 192) true)
              (Tree.witness (155 / 192) false))
            (Tree.witness (-53 / 96) true)))
        (Tree.witness (-33 / 64) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (83 / 96) false)
        (Tree.witness (64 / 57) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (151 / 192) false)
                (Tree.split
                  (Tree.witness (35 / 48) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-89 / 192) true)
                          (Tree.witness (1 / 6) true))
                        (Tree.witness (31 / 192) true))
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-47 / 96) true)
                          (Tree.split
                            (Tree.witness (11 / 16) false)
                            (Tree.witness (15679283 / 100000000) true)))
                        (Tree.witness (3 / 16) true)))
                    (Tree.witness (145 / 192) false))))
              (Tree.witness (23 / 32) false))
            (Tree.witness (73 / 96) false))
          (Tree.witness (35 / 48) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-97 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) true)
                    (Tree.witness (-49 / 96) true))
                  (Tree.witness (-1 / 2) true)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-11 / 24) true)
                    (Tree.witness (-33 / 64) true))
                  (Tree.witness (-49 / 96) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) true)
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) true)
                      (Tree.witness (133 / 192) false)))
                  (Tree.witness (15679283 / 100000000) true))))
            (Tree.split
              (Tree.witness (-97 / 192) true)
              (Tree.split
                (Tree.witness (-97 / 192) true)
                (Tree.split
                  (Tree.witness (17 / 24) false)
                  (Tree.witness (-1 / 2) true)))))
          (Tree.split
            (Tree.witness (95 / 96) false)
            (Tree.witness (-53 / 96) true))))))

private theorem cover0LRLLRL : Exterior true true true (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true true true (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 cover0LRLLRLTree (by decide +kernel)

private def cover0LRLLRRTree : Tree :=
  (Tree.split
    (Tree.witness (-33 / 64) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-31 / 64) true)
          (Tree.witness (5 / 6) false))
        (Tree.witness (-101 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-49 / 96) true)
                (Tree.split
                  (Tree.witness (67 / 96) false)
                  (Tree.witness (-49 / 96) true)))
              (Tree.witness (11 / 16) false))
            (Tree.witness (-23 / 48) true))
          (Tree.split
            (Tree.witness (23 / 32) false)
            (Tree.witness (-37 / 64) true)))
        (Tree.witness (-33 / 64) true))))

private theorem cover0LRLLRR : Exterior true true true (⟨(-1 / 2), (0), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true true true (⟨(-1 / 2), (0), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 cover0LRLLRRTree (by decide +kernel)


private theorem cover0LRLLR : Exterior true true true (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(-1 / 2), (0), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover0LRLLRL) (hr.symm ▸ cover0LRLLRR)


private theorem cover0LRLL : Exterior true true true (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover0LRLLL) (hr.symm ▸ cover0LRLLR)

public theorem cover0LRLL_checked : Exterior true true true (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) := cover0LRLL
private def cover5LLRRRRRRRLLLLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-50000000 / 38852541) false)
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-50000000 / 38852541) false)
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.witness (-50000000 / 38852541) false)))))
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.witness (-50000000 / 38852541) false))))

private theorem cover5LLRRRRRRRLLLLLL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) 0 cover5LLRRRRRRRLLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLLLLLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-50000000 / 18699419) true)
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 113) false)
        (Tree.split
          (Tree.witness (-64 / 49) false)
          (Tree.witness (192 / 109) false)))
      (Tree.witness (-96 / 35) true)))

private theorem cover5LLRRRRRRRLLLLLRL : Exterior false true false (⟨(-1 / 2), (-3 / 8), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-3 / 8), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 1 cover5LLRRRRRRRLLLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLLLLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-192 / 71) true))
              (Tree.witness (-50000000 / 18699419) true))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.witness (-192 / 71) true)
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.witness (-50000000 / 18699419) true))

private theorem cover5LLRRRRRRRLLLLLRRL : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 2 cover5LLRRRRRRRLLLLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLLLLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 115) false)
            (Tree.witness (-50000000 / 18699419) true))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.witness (-64 / 49) false))
                      (Tree.witness (-50000000 / 18699419) true))
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (192 / 41) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.split
                    (Tree.witness (-192 / 71) true)
                    (Tree.witness (25000000 / 5300587) true))))
              (Tree.witness (-192 / 149) false)))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (25000000 / 5300587) true))))))
      (Tree.witness (32 / 19) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (64 / 37) false))
              (Tree.witness (-64 / 49) false))
            (Tree.witness (-50000000 / 18699419) true))
          (Tree.split
            (Tree.witness (48 / 29) false)
            (Tree.witness (-50000000 / 38852541) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 49) false)
                (Tree.split
                  (Tree.witness (32 / 19) false)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (192 / 41) true))))
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (192 / 115) false))
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-96 / 73) false))))))
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.split
                    (Tree.witness (-64 / 49) false)
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (192 / 41) true)))
            (Tree.witness (-64 / 49) false))))
      (Tree.split
        (Tree.witness (192 / 113) false)
        (Tree.split
          (Tree.witness (-55 / 192) true)
          (Tree.witness (192 / 115) false)))))

private theorem cover5LLRRRRRRRLLLLLRRRL : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 8), (-1 / 4), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 3 cover5LLRRRRRRRLLLLLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLLLLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 71) true)
          (Tree.witness (192 / 113) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 23) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-48 / 17) true))
            (Tree.witness (-64 / 49) false))
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-35 / 96) true))
              (Tree.witness (-64 / 49) false))))))
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.witness (-64 / 49) false)
        (Tree.split
          (Tree.witness (-64 / 23) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.witness (48 / 11) true))
              (Tree.witness (-192 / 143) false))
            (Tree.witness (-192 / 149) false))))))

private theorem cover5LLRRRRRRRLLLLLRRRR : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 8), (-1 / 4), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 3 cover5LLRRRRRRRLLLLLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLLLLLRRR : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-3 / 8), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-3 / 8), (-1 / 4), (-3 / 8), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 2 = (⟨(-3 / 8), (-1 / 4), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 8), (-1 / 4), (-3 / 8), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 2 = (⟨(-3 / 8), (-1 / 4), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 8), (-1 / 4), (-3 / 8), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLLLLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLLLLLRRRR)


private theorem cover5LLRRRRRRRLLLLLRR : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 1 = (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 1 = (⟨(-3 / 8), (-1 / 4), (-3 / 8), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLLLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLLLLLRRR)


private theorem cover5LLRRRRRRRLLLLLR : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 2), (-3 / 8), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 0 = (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLLLLLRR)


private theorem cover5LLRRRRRRRLLLLL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (0), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (0), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (0), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLLLLLR)

private def cover5LLRRRRRRRLLLLRLTree : Tree :=
  (Tree.witness (-48 / 37) false)

private theorem cover5LLRRRRRRRLLLLRL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (3 / 4), (1), (0), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (3 / 4), (1), (0), (1 / 4)⟩ : Box) 0 cover5LLRRRRRRRLLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLLLLRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-192 / 71) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.witness (192 / 113) false))
        (Tree.split
          (Tree.witness (-96 / 73) false)
          (Tree.witness (96 / 59) false)))
      (Tree.witness (-48 / 37) false)))

private theorem cover5LLRRRRRRRLLLLRRL : Exterior false true false (⟨(-1 / 2), (-3 / 8), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-3 / 8), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) 1 cover5LLRRRRRRRLLLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLLLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 67) true)
        (Tree.witness (-49 / 192) true))
      (Tree.witness (-4 / 3) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 145) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-48 / 37) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-48 / 37) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-96 / 73) false)
                    (Tree.split
                      (Tree.witness (192 / 115) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (48 / 29) false)
                          (Tree.witness (-96 / 73) false))
                        (Tree.witness (192 / 41) true))))
                  (Tree.split
                    (Tree.witness (-96 / 73) false)
                    (Tree.split
                      (Tree.witness (192 / 119) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.witness (-96 / 73) false))
                        (Tree.witness (192 / 121) false)))))
                (Tree.witness (-64 / 49) false))))
          (Tree.split
            (Tree.witness (192 / 121) false)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (192 / 115) false)
                (Tree.split
                  (Tree.witness (192 / 119) false)
                  (Tree.split
                    (Tree.witness (-192 / 143) false)
                    (Tree.witness (-1638027 / 6250000) true)))))))
        (Tree.split
          (Tree.split
            (Tree.witness (-4 / 3) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-47 / 192) true)
                (Tree.witness (-48 / 37) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 145) false)
                    (Tree.split
                      (Tree.witness (-96 / 71) false)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.split
                          (Tree.witness (-1 / 4) true)
                          (Tree.witness (-4 / 3) false)))))
                  (Tree.split
                    (Tree.witness (-4 / 3) false)
                    (Tree.witness (-49 / 192) true)))
                (Tree.witness (-96 / 73) false))))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (8 / 5) false))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 143) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-1638027 / 6250000) true)))))))
      (Tree.witness (-4 / 3) false)))

private theorem cover5LLRRRRRRRLLLLRRR : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) 1 cover5LLRRRRRRRLLLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLLLLRR : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 2), (-3 / 8), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) 0 = (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLLLLRRR)


private theorem cover5LLRRRRRRRLLLLR : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (3 / 4), (1), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (3 / 4), (1), (0), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (3 / 4), (1), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (3 / 4), (1), (0), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (3 / 4), (1), (0), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLLLLRR)


private theorem cover5LLRRRRRRRLLLL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (3 / 4), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLLLLR)

private def cover5LLRRRRRRRLLLRTree : Tree :=
  (Tree.witness (-50000000 / 38852541) false)

private theorem cover5LLRRRRRRRLLLR : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 3 cover5LLRRRRRRRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLLL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLLLR)

private def cover5LLRRRRRRRLLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.witness (192 / 37) true))
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.witness (-50000000 / 38852541) false))
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (-131 / 192) true))
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.witness (-50000000 / 38852541) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (96 / 19) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-50000000 / 38852541) false))
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-50000000 / 38852541) false)
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.witness (-48 / 37) false))
                  (Tree.witness (-50000000 / 38852541) false))
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-50000000 / 38852541) false))))))
        (Tree.witness (-50000000 / 38852541) false))
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5LLRRRRRRRLLRLLL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) 0 cover5LLRRRRRRRLLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (64 / 39) false)
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.witness (64 / 37) false))))
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
      (Tree.split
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
                    (Tree.witness (-4 / 3) false)))
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 49) false)
              (Tree.split
                (Tree.witness (-64 / 49) false)
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.witness (-64 / 49) false)
            (Tree.split
              (Tree.witness (192 / 115) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.witness (-96 / 73) false))
                (Tree.witness (25000000 / 5300587) true))))))
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRRRLLRLLR : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 0 cover5LLRRRRRRRLLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLLRLL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (0), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (0), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (0), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLLRLLR)

private def cover5LLRRRRRRRLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-48 / 37) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.witness (-131 / 192) true))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-4 / 3) false)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-137 / 192) true)))
            (Tree.split
              (Tree.witness (96 / 61) false)
              (Tree.split
                (Tree.witness (-192 / 143) false)
                (Tree.witness (25000000 / 5300587) true)))))
        (Tree.witness (-50000000 / 38852541) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.witness (-64 / 49) false)
              (Tree.split
                (Tree.witness (-64 / 49) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (24 / 5) true)
                    (Tree.split
                      (Tree.witness (-67 / 96) true)
                      (Tree.witness (25000000 / 5300587) true)))
                  (Tree.witness (-50000000 / 38852541) false)))))
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.split
              (Tree.witness (-192 / 145) false)
              (Tree.split
                (Tree.witness (-192 / 145) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-67 / 96) true)
                      (Tree.split
                        (Tree.witness (-4 / 3) false)
                        (Tree.split
                          (Tree.witness (-4 / 3) false)
                          (Tree.witness (25000000 / 5300587) true))))
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.split
                        (Tree.witness (-192 / 143) false)
                        (Tree.witness (9 / 64) false))))
                  (Tree.witness (-48 / 37) false))))))
        (Tree.witness (-50000000 / 38852541) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-137 / 192) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-133 / 192) true)))
          (Tree.split
            (Tree.witness (-23 / 32) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (-96 / 71) false)
                      (Tree.witness (25000000 / 5300587) true)))
                  (Tree.witness (-64 / 49) false))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (-35 / 48) true)
                      (Tree.witness (25000000 / 5300587) true)))
                  (Tree.witness (-139 / 192) true))
                (Tree.witness (25000000 / 5300587) true)))))
        (Tree.witness (-45 / 64) true))))

private theorem cover5LLRRRRRRRLLRLRL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (3 / 4), (1), (0), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (3 / 4), (1), (0), (1 / 4)⟩ : Box) 0 cover5LLRRRRRRRLLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (48 / 31) false)
      (Tree.witness (-4 / 3) false))
    (Tree.witness (32 / 21) false))

private theorem cover5LLRRRRRRRLLRLRRL : Exterior false true false (⟨(-1 / 2), (-3 / 8), (-1 / 4), (0), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-3 / 8), (-1 / 4), (0), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) 1 cover5LLRRRRRRRLLRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLLRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 39) false)
              (Tree.witness (-48 / 37) false))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 145) false)
                    (Tree.split
                      (Tree.witness (-4 / 3) false)
                      (Tree.witness (25000000 / 5300587) true)))
                  (Tree.witness (192 / 41) true)))
              (Tree.witness (-192 / 145) false))
            (Tree.witness (32 / 7) true)))
        (Tree.witness (48 / 11) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 61) false)
                (Tree.witness (-64 / 47) false))
              (Tree.witness (-64 / 49) false))
            (Tree.split
              (Tree.witness (192 / 119) false)
              (Tree.witness (-4 / 3) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-4 / 3) false)
                    (Tree.split
                      (Tree.witness (-4 / 3) false)
                      (Tree.split
                        (Tree.witness (32 / 7) true)
                        (Tree.witness (-96 / 73) false))))
                  (Tree.witness (192 / 121) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-4 / 3) false)
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-192 / 145) false))))
                  (Tree.split
                    (Tree.witness (8 / 5) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-15 / 64) true)
                        (Tree.witness (-96 / 71) false))
                      (Tree.witness (192 / 121) false)))))
              (Tree.witness (-4 / 3) false))
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (48 / 31) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (192 / 41) true)
                        (Tree.witness (-192 / 143) false))
                      (Tree.witness (25000000 / 5300587) true)))
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (-64 / 47) false))))
        (Tree.witness (64 / 41) false)))
    (Tree.split
      (Tree.split
        (Tree.witness (-64 / 49) false)
        (Tree.split
          (Tree.witness (-64 / 47) false)
          (Tree.split
            (Tree.witness (-64 / 47) false)
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.witness (-4 / 3) false)))))
      (Tree.witness (-192 / 139) false)))

private theorem cover5LLRRRRRRRLLRLRRRL : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-1 / 4), (-1 / 8), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 8), (-1 / 4), (-1 / 4), (-1 / 8), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) 2 cover5LLRRRRRRRLLRLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLLRLRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.split
            (Tree.witness (-192 / 143) false)
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 71) false)
          (Tree.split
            (Tree.witness (-192 / 143) false)
            (Tree.witness (-67 / 96) true)))
        (Tree.witness (48 / 11) true))))

private theorem cover5LLRRRRRRRLLRLRRRR : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-1 / 8), (0), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 8), (-1 / 4), (-1 / 8), (0), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) 2 cover5LLRRRRRRRLLRLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLLRLRRR : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-3 / 8), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) 1 = (⟨(-3 / 8), (-1 / 4), (-1 / 4), (-1 / 8), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 8), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) 1 = (⟨(-3 / 8), (-1 / 4), (-1 / 8), (0), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 8), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLLRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLLRLRRRR)


private theorem cover5LLRRRRRRRLLRLRR : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 2), (-3 / 8), (-1 / 4), (0), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) 0 = (⟨(-3 / 8), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLLRLRRR)


private theorem cover5LLRRRRRRRLLRLR : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (3 / 4), (1), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (3 / 4), (1), (0), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (3 / 4), (1), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (3 / 4), (1), (0), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (3 / 4), (1), (0), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLLRLRR)


private theorem cover5LLRRRRRRRLLRL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (3 / 4), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLLRLR)

private def cover5LLRRRRRRRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-4 / 3) false))
            (Tree.witness (-50000000 / 38852541) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (-48 / 37) false)
                  (Tree.split
                    (Tree.witness (-48 / 37) false)
                    (Tree.witness (192 / 41) true))))
              (Tree.witness (-64 / 49) false))
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (-65 / 96) true)
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (-192 / 143) false)))))
    (Tree.witness (-64 / 47) false))

private theorem cover5LLRRRRRRRLLRR : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (3 / 4), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (3 / 4), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 3 cover5LLRRRRRRRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLLR : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (3 / 4), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLLRR)


private theorem cover5LLRRRRRRRLL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLLR)

public theorem cover5LLRRRRRRRLL_checked : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := cover5LLRRRRRRRLL
private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLRTree : Tree :=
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
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-17 / 64) true)))))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.witness (-17 / 64) true)))
      (Tree.witness (192 / 41) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLRTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLR_checked : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLR
private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-50000000 / 38852541) false)))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-48 / 37) false)))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-48 / 37) false))))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.witness (-48 / 37) false)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-192 / 149) false))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-48 / 37) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-48 / 37) false))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.witness (-48 / 37) false))
                  (Tree.witness (192 / 41) true)))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-48 / 37) false))
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.witness (-48 / 37) false))))
              (Tree.witness (-1638027 / 6250000) true)))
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
            (Tree.witness (-48 / 37) false)))
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-192 / 149) false)
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.witness (-48 / 37) false))
                  (Tree.witness (25000000 / 5300587) true))))))))
    (Tree.witness (-17 / 64) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRLRLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (77 / 128), (155 / 256), (35 / 128), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (77 / 128), (155 / 256), (35 / 128), (9 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-48 / 37) false)
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.witness (-48 / 37) false))
          (Tree.witness (-50000000 / 38852541) false)))
      (Tree.split
        (Tree.split
          (Tree.split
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
                        (Tree.witness (-48 / 37) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.witness (-48 / 37) false))))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-48 / 37) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.witness (-48 / 37) false))
                  (Tree.witness (192 / 41) true)))
              (Tree.witness (192 / 41) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-48 / 37) false))
                  (Tree.split
                    (Tree.witness (29 / 192) false)
                    (Tree.witness (-48 / 37) false))))
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (192 / 41) true)))))
          (Tree.witness (-48 / 37) false))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRLRLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (155 / 256), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (155 / 256), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRLRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 3 = (⟨(-23 / 128), (-45 / 256), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (77 / 128), (155 / 256), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 3 = (⟨(-23 / 128), (-45 / 256), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (155 / 256), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRLRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-192 / 149) false)
      (Tree.split
        (Tree.witness (-48 / 37) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-48 / 37) false))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-48 / 37) false)))))
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.witness (-48 / 37) false)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-48 / 37) false))
            (Tree.witness (-192 / 149) false))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRLRR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-95 / 256), (-47 / 128), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-95 / 256), (-47 / 128), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 2 = (⟨(-23 / 128), (-45 / 256), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-95 / 256), (-47 / 128), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 2 = (⟨(-23 / 128), (-45 / 256), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-95 / 256), (-47 / 128), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 1 = (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 1 = (⟨(-23 / 128), (-45 / 256), (-95 / 256), (-47 / 128), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRLR)

public theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRL_checked : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRL
private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.witness (-50000000 / 38852541) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 49) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.witness (-48 / 37) false)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLLLLLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLRLRLLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRLLLLLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-9 / 32) true)
    (Tree.witness (-96 / 35) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLLLLLRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLRLRLLLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRLLLLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-9 / 32) true)
            (Tree.witness (-48 / 37) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 49) false)
                (Tree.witness (-55 / 192) true))
              (Tree.split
                (Tree.witness (-64 / 49) false)
                (Tree.witness (-9 / 32) true)))
            (Tree.witness (-48 / 37) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.split
                    (Tree.witness (-55 / 192) true)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.split
                    (Tree.witness (-9 / 32) true)
                    (Tree.witness (-5 / 8) true)))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-7 / 24) true))
              (Tree.witness (-96 / 73) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-9 / 32) true))
              (Tree.split
                (Tree.witness (-119 / 192) true)
                (Tree.witness (-9 / 32) true)))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-64 / 49) false)
                  (Tree.witness (-60607241 / 100000000) true)))))))
      (Tree.witness (-7 / 24) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 73) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.witness (-9 / 32) true))
              (Tree.witness (-96 / 73) false))
            (Tree.witness (-48 / 37) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-53 / 192) true)
                      (Tree.witness (-60607241 / 100000000) true))))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-13 / 48) true))
            (Tree.witness (-64 / 49) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 49) false)
                  (Tree.witness (-121 / 192) true))
                (Tree.witness (-9 / 32) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 49) false)
                  (Tree.witness (-5 / 8) true))
                (Tree.witness (-53 / 192) true)))
            (Tree.witness (-96 / 73) false))))
      (Tree.witness (-7 / 24) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLLLLLRRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (9 / 16), (37 / 64), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (9 / 16), (37 / 64), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLRLRLLLLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRLLLLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-48 / 37) false)
      (Tree.split
        (Tree.witness (-9 / 32) true)
        (Tree.split
          (Tree.witness (-19 / 64) true)
          (Tree.split
            (Tree.witness (-55 / 192) true)
            (Tree.witness (-64 / 49) false)))))
    (Tree.split
      (Tree.witness (-48 / 37) false)
      (Tree.split
        (Tree.witness (-9 / 32) true)
        (Tree.split
          (Tree.witness (-7 / 24) true)
          (Tree.split
            (Tree.witness (-55 / 192) true)
            (Tree.witness (-48 / 37) false))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLLLLLRRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (37 / 64), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (37 / 64), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLRLRLLLLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLLLLLRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 2 = (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (9 / 16), (37 / 64), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 2 = (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (37 / 64), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLLLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLLLLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLLLLLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 1 = (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 1 = (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLLLLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 0 = (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 0 = (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLLLLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRLLLLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLLLLR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (11 / 32), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (11 / 32), (3 / 8)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLRLRLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLLLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (3 / 8)⟩ : Box) 4 = (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (3 / 8)⟩ : Box) 4 = (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (3 / 8)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLLLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-13 / 48) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-96 / 73) false))
          (Tree.witness (-50000000 / 38852541) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (-64 / 49) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 49) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-53 / 192) true)
                    (Tree.witness (-64 / 49) false))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-96 / 73) false)
                        (Tree.witness (-53 / 192) true))
                      (Tree.split
                        (Tree.witness (-64 / 49) false)
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.witness (-64 / 49) false))))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 49) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-48 / 37) false))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-64 / 49) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (-192 / 145) false))
                    (Tree.witness (-64 / 49) false))))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-96 / 73) false))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLLLR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRLRLRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 3 = (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 3 = (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-192 / 149) false)
      (Tree.witness (-7 / 24) true))
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.witness (-55 / 192) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLLR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (19 / 32), (5 / 8), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (19 / 32), (5 / 8), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLRLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 2 = (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 2 = (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (19 / 32), (5 / 8), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLLR)

public theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLL_checked : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLRLRLRLRLL
private def cover5LLRRRRRRRLRLLRRRRRLRLRLLLLLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-21 / 32) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-29 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-125 / 192) true)
              (Tree.witness (-61 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-7 / 24) true)
                (Tree.witness (-127 / 192) true))
              (Tree.witness (-5 / 16) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-21 / 32) true)
              (Tree.witness (-59 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-55 / 192) true)
                  (Tree.witness (-2 / 3) true))
                (Tree.witness (-2 / 3) true))
              (Tree.witness (-29 / 96) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-19 / 64) true)
                (Tree.witness (-2 / 3) true)))
            (Tree.split
              (Tree.witness (-43 / 64) true)
              (Tree.split
                (Tree.witness (-19 / 64) true)
                (Tree.witness (-127 / 192) true))))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-127 / 192) true)
              (Tree.witness (-61 / 192) true))
            (Tree.witness (-7 / 24) true))
          (Tree.split
            (Tree.witness (-125 / 192) true)
            (Tree.split
              (Tree.witness (-65 / 96) true)
              (Tree.witness (-5 / 16) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (-21 / 32) true)
            (Tree.split
              (Tree.witness (-65 / 96) true)
              (Tree.witness (-19 / 64) true)))
          (Tree.witness (-43 / 64) true)))))

private theorem cover5LLRRRRRRRLRLLRRRRRLRLRLLLLLLL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (5 / 8), (21 / 32), (3 / 4), (25 / 32), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (5 / 8), (21 / 32), (3 / 4), (25 / 32), (3 / 8), (7 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLRRRRRLRLRLLLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRRRRLRLRLLLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (1 / 8) false)
          (Tree.witness (-43 / 64) true))
        (Tree.witness (-65 / 96) true))
      (Tree.witness (-65 / 96) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-55 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-7 / 24) true)
                  (Tree.witness (-127 / 192) true))
                (Tree.witness (-2 / 3) true))
              (Tree.witness (-29 / 96) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-7 / 24) true)
                  (Tree.split
                    (Tree.witness (1 / 8) false)
                    (Tree.witness (-43 / 64) true)))
                (Tree.witness (-21 / 32) true))
              (Tree.witness (-29 / 96) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-43 / 64) true)
              (Tree.split
                (Tree.witness (-19 / 64) true)
                (Tree.witness (-125 / 192) true)))
            (Tree.split
              (Tree.witness (-2 / 3) true)
              (Tree.witness (-7 / 24) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-7 / 24) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-43 / 64) true)
              (Tree.witness (-59 / 192) true))
            (Tree.witness (1 / 8) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-65 / 96) true)
              (Tree.witness (-19 / 64) true))
            (Tree.witness (23 / 192) false))
          (Tree.witness (-2 / 3) true)))))

private theorem cover5LLRRRRRRRLRLLRRRRRLRLRLLLLLLR : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (5 / 8), (21 / 32), (25 / 32), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (5 / 8), (21 / 32), (25 / 32), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLRRRRRLRLRLLLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRRRRLRLRLLLLLL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (5 / 8), (21 / 32), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (5 / 8), (21 / 32), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 3 = (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (5 / 8), (21 / 32), (3 / 4), (25 / 32), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (5 / 8), (21 / 32), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 3 = (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (5 / 8), (21 / 32), (25 / 32), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (5 / 8), (21 / 32), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLRRRRRLRLRLLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRRRRLRLRLLLLLLR)

private def cover5LLRRRRRRRLRLLRRRRRLRLRLLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-5 / 16) true))
              (Tree.split
                (Tree.witness (-43 / 64) true)
                (Tree.witness (-59 / 192) true)))
            (Tree.witness (-2 / 3) true))
          (Tree.witness (-2 / 3) true))
        (Tree.witness (-43 / 64) true)))
    (Tree.split
      (Tree.witness (-11 / 16) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-2 / 3) true)
                (Tree.witness (-59 / 192) true))
              (Tree.witness (-48 / 35) false))
            (Tree.witness (-125 / 192) true))
          (Tree.witness (-127 / 192) true))
        (Tree.witness (-2 / 3) true))))

private theorem cover5LLRRRRRRRLRLLRRRRRLRLRLLLLLR : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (21 / 32), (11 / 16), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (21 / 32), (11 / 16), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLRRRRRLRLRLLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRRRRLRLRLLLLL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 2 = (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (5 / 8), (21 / 32), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 2 = (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (21 / 32), (11 / 16), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLRRRRRLRLRLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRRRRLRLRLLLLLR)

private def cover5LLRRRRRRRLRLLRRRRRLRLRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-31 / 48) true)
                (Tree.split
                  (Tree.witness (-65 / 96) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-7 / 24) true)
                      (Tree.witness (-127 / 192) true))
                    (Tree.witness (-2 / 3) true))))
              (Tree.witness (-43 / 64) true))
            (Tree.witness (-65 / 96) true))
          (Tree.witness (-65 / 96) true)))
      (Tree.split
        (Tree.witness (-133 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-65 / 96) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-7 / 24) true)
                      (Tree.witness (-125 / 192) true))
                    (Tree.witness (-127 / 192) true)))
                (Tree.split
                  (Tree.witness (-43 / 64) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-7 / 24) true)
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-43 / 64) true)
                            (Tree.witness (-19 / 64) true))
                          (Tree.split
                            (Tree.witness (-43 / 64) true)
                            (Tree.witness (-19 / 64) true)))
                        (Tree.witness (-2 / 3) true)))
                    (Tree.split
                      (Tree.witness (-55 / 192) true)
                      (Tree.witness (-43 / 64) true)))))
              (Tree.witness (-2 / 3) true))
            (Tree.witness (-43 / 64) true))
          (Tree.witness (-43 / 64) true))))
    (Tree.witness (-131 / 192) true))

private theorem cover5LLRRRRRRRLRLLRRRRRLRLRLLLLR : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 2 cover5LLRRRRRRRLRLLRRRRRLRLRLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRRRRLRLRLLLL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 1 = (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 1 = (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLRRRRRLRLRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRRRRLRLRLLLLR)

private def cover5LLRRRRRRRLRLLRRRRRLRLRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-31 / 48) true)
        (Tree.witness (23 / 192) false))
      (Tree.witness (-11 / 16) true))
    (Tree.witness (-133 / 192) true))

private theorem cover5LLRRRRRRRLRLLRRRRRLRLRLLLR : Exterior false true false (⟨(-3 / 32), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 32), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 1 cover5LLRRRRRRRLRLLRRRRRLRLRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRRRRLRLRLLL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 0 = (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 0 = (⟨(-3 / 32), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLRRRRRLRLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRRRRLRLRLLLR)

private def cover5LLRRRRRRRLRLLRRRRRLRLRLLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-5 / 16) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-59 / 192) true)
          (Tree.split
            (Tree.witness (-31 / 96) true)
            (Tree.split
              (Tree.witness (-59 / 192) true)
              (Tree.witness (-127 / 192) true))))
        (Tree.witness (-11 / 32) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-29 / 96) true)
          (Tree.split
            (Tree.witness (-61 / 192) true)
            (Tree.split
              (Tree.witness (-59 / 192) true)
              (Tree.split
                (Tree.witness (-21 / 32) true)
                (Tree.split
                  (Tree.witness (-131 / 192) true)
                  (Tree.witness (-31 / 96) true))))))
        (Tree.witness (-65 / 192) true))))

private theorem cover5LLRRRRRRRLRLLRRRRRLRLRLLRLL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) 2 cover5LLRRRRRRRLRLLRRRRRLRLRLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRRRRLRLRLLRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-59 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-29 / 96) true)
                (Tree.witness (-127 / 192) true))
              (Tree.witness (-21 / 64) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-29 / 96) true)
                (Tree.witness (-21 / 32) true))
              (Tree.witness (-31 / 96) true))))
        (Tree.split
          (Tree.witness (96 / 23) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-43 / 64) true)
              (Tree.witness (64 / 15) true))
            (Tree.split
              (Tree.witness (-43 / 64) true)
              (Tree.split
                (Tree.witness (-29 / 96) true)
                (Tree.split
                  (Tree.witness (-5 / 16) true)
                  (Tree.witness (-2 / 3) true)))))))
      (Tree.split
        (Tree.split
          (Tree.witness (-19 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-43 / 64) true)
              (Tree.witness (-31 / 96) true))
            (Tree.split
              (Tree.witness (-43 / 64) true)
              (Tree.witness (-61 / 192) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-65 / 96) true)
              (Tree.witness (-59 / 192) true))
            (Tree.split
              (Tree.witness (-65 / 96) true)
              (Tree.witness (-29 / 96) true)))
          (Tree.witness (-43 / 64) true))))
    (Tree.witness (-31 / 96) true))

private theorem cover5LLRRRRRRRLRLLRRRRRLRLRLLRLRLL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (3 / 4), (25 / 32), (7 / 16), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (3 / 4), (25 / 32), (7 / 16), (1 / 2)⟩ : Box) 4 cover5LLRRRRRRRLRLLRRRRRLRLRLLRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRRRRLRLRLLRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-29 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-19 / 64) true)
                (Tree.split
                  (Tree.witness (-59 / 192) true)
                  (Tree.witness (-2 / 3) true)))
              (Tree.witness (-61 / 192) true))
            (Tree.witness (-7 / 24) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-7 / 24) true)
                  (Tree.witness (64 / 15) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-19 / 64) true)
                    (Tree.witness (-43 / 64) true))
                  (Tree.witness (-43 / 64) true)))
              (Tree.witness (-59 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-19 / 64) true)
                  (Tree.witness (96 / 23) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-19 / 64) true)
                    (Tree.witness (-2 / 3) true))
                  (Tree.witness (-2 / 3) true)))
              (Tree.witness (-59 / 192) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-2 / 3) true)
              (Tree.split
                (Tree.witness (-29 / 96) true)
                (Tree.split
                  (Tree.witness (-5 / 16) true)
                  (Tree.witness (-2 / 3) true))))
            (Tree.split
              (Tree.witness (-127 / 192) true)
              (Tree.split
                (Tree.witness (-29 / 96) true)
                (Tree.split
                  (Tree.witness (-59 / 192) true)
                  (Tree.split
                    (Tree.witness (-29 / 96) true)
                    (Tree.witness (-43 / 64) true))))))))
      (Tree.split
        (Tree.split
          (Tree.witness (-19 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-43 / 64) true)
              (Tree.witness (-61 / 192) true))
            (Tree.split
              (Tree.witness (-2 / 3) true)
              (Tree.witness (-5 / 16) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-43 / 64) true)
              (Tree.witness (-29 / 96) true))
            (Tree.split
              (Tree.witness (-43 / 64) true)
              (Tree.witness (-19 / 64) true)))
          (Tree.witness (-127 / 192) true))))
    (Tree.witness (-61 / 192) true))

private theorem cover5LLRRRRRRRLRLLRRRRRLRLRLLRLRLR : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (25 / 32), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (25 / 32), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) 4 cover5LLRRRRRRRLRLLRRRRRLRLRLLRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRRRRLRLRLLRLRL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (3 / 4), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (3 / 4), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (3 / 4), (25 / 32), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (3 / 4), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (25 / 32), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (3 / 4), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLRRRRRLRLRLLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRRRRLRLRLLRLRLR)

private def cover5LLRRRRRRRLRLLRRRRRLRLRLLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-2 / 3) true)
                (Tree.witness (-31 / 96) true))
              (Tree.split
                (Tree.witness (-2 / 3) true)
                (Tree.witness (-61 / 192) true)))
            (Tree.witness (-127 / 192) true))
          (Tree.witness (-127 / 192) true))
        (Tree.witness (-2 / 3) true))
      (Tree.split
        (Tree.witness (-61 / 192) true)
        (Tree.split
          (Tree.witness (-1 / 3) true)
          (Tree.split
            (Tree.witness (-61 / 192) true)
            (Tree.witness (-21 / 32) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-127 / 192) true)
                (Tree.witness (-61 / 192) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-29 / 96) true)
                    (Tree.witness (-43 / 64) true))
                  (Tree.witness (-43 / 64) true))
                (Tree.witness (-5 / 16) true)))
            (Tree.split
              (Tree.witness (-125 / 192) true)
              (Tree.split
                (Tree.witness (-65 / 96) true)
                (Tree.witness (-59 / 192) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-21 / 32) true)
              (Tree.split
                (Tree.witness (-131 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-29 / 96) true)
                    (Tree.witness (-43 / 64) true))
                  (Tree.witness (-43 / 64) true))))
            (Tree.witness (-65 / 96) true)))
        (Tree.witness (-125 / 192) true))
      (Tree.split
        (Tree.witness (-59 / 192) true)
        (Tree.split
          (Tree.witness (-31 / 96) true)
          (Tree.split
            (Tree.witness (-5 / 16) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-65 / 96) true)
                (Tree.witness (-1 / 3) true))
              (Tree.split
                (Tree.witness (-65 / 96) true)
                (Tree.witness (-21 / 64) true))))))))

private theorem cover5LLRRRRRRRLRLLRRRRRLRLRLLRLRR : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (21 / 32), (11 / 16), (3 / 4), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (21 / 32), (11 / 16), (3 / 4), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) 3 cover5LLRRRRRRRLRLLRRRRRLRLRLLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRRRRLRLRLLRLR : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (3 / 4), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (21 / 32), (11 / 16), (3 / 4), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLRRRRRLRLRLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRRRRLRLRLLRLRR)


private theorem cover5LLRRRRRRRLRLLRRRRRLRLRLLRL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLRRRRRLRLRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRRRRLRLRLLRLR)

private def cover5LLRRRRRRRLRLLRRRRRLRLRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-5 / 16) true)
            (Tree.split
              (Tree.witness (-31 / 96) true)
              (Tree.split
                (Tree.witness (-59 / 192) true)
                (Tree.witness (-43 / 64) true))))
          (Tree.witness (-11 / 32) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-59 / 192) true)
            (Tree.witness (23 / 192) false))
          (Tree.witness (-65 / 192) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-61 / 192) true)
              (Tree.witness (-2 / 3) true))
            (Tree.witness (-43 / 64) true))
          (Tree.witness (-11 / 32) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-5 / 16) true)
              (Tree.witness (-127 / 192) true))
            (Tree.witness (-127 / 192) true))
          (Tree.witness (-1 / 3) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-65 / 96) true)
                    (Tree.witness (-31 / 96) true))
                  (Tree.split
                    (Tree.witness (-65 / 96) true)
                    (Tree.witness (-61 / 192) true)))
                (Tree.witness (-43 / 64) true))
              (Tree.witness (-65 / 96) true))
            (Tree.witness (-65 / 96) true))
          (Tree.witness (-59 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-65 / 96) true)
                    (Tree.witness (-61 / 192) true))
                  (Tree.split
                    (Tree.witness (-43 / 64) true)
                    (Tree.witness (-5 / 16) true)))
                (Tree.witness (-2 / 3) true))
              (Tree.witness (-43 / 64) true))
            (Tree.witness (-43 / 64) true))
          (Tree.split
            (Tree.witness (-5 / 16) true)
            (Tree.split
              (Tree.witness (-31 / 96) true)
              (Tree.split
                (Tree.witness (-5 / 16) true)
                (Tree.witness (-127 / 192) true))))))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-21 / 64) true)
              (Tree.witness (-2 / 3) true))
            (Tree.witness (-2 / 3) true)))
        (Tree.split
          (Tree.witness (-131 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-31 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-127 / 192) true)
                  (Tree.split
                    (Tree.witness (-131 / 192) true)
                    (Tree.witness (-21 / 64) true)))
                (Tree.witness (-65 / 96) true)))
            (Tree.witness (-21 / 32) true))))))

private theorem cover5LLRRRRRRRLRLLRRRRRLRLRLLRR : Exterior false true false (⟨(-3 / 32), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 32), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) 1 cover5LLRRRRRRRLRLLRRRRRLRLRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRRRRLRLRLLR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) 0 = (⟨(-3 / 32), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLRRRRRLRLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRRRRLRLRLLRR)


private theorem cover5LLRRRRRRRLRLLRRRRRLRLRLL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (3 / 8), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (3 / 8), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (3 / 8), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLRRRRRLRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRRRRLRLRLLR)

private def cover5LLRRRRRRRLRLLRRRRRLRLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (23 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-7 / 24) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (23 / 192) false)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.witness (23 / 192) false))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-127 / 192) true)
                      (Tree.witness (-7 / 24) true))
                    (Tree.witness (25 / 192) false))))
              (Tree.witness (23 / 192) false)))
          (Tree.witness (23 / 192) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-131 / 192) true)
            (Tree.split
              (Tree.witness (-64 / 47) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (23 / 192) false)
                  (Tree.witness (-65 / 96) true))
                (Tree.witness (-131 / 192) true))))
          (Tree.split
            (Tree.witness (-65 / 96) true)
            (Tree.split
              (Tree.witness (-64 / 47) false)
              (Tree.witness (11 / 96) false)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-133 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-43 / 64) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-19 / 64) true)
                          (Tree.split
                            (Tree.witness (-55 / 192) true)
                            (Tree.witness (-21 / 32) true)))
                        (Tree.witness (1 / 8) false)))
                    (Tree.witness (1 / 8) false))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-11 / 16) true)
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-55 / 192) true)
                            (Tree.witness (-43 / 64) true))
                          (Tree.witness (-65 / 96) true))
                        (Tree.witness (-65 / 96) true)))
                    (Tree.split
                      (Tree.witness (-11 / 16) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-9 / 32) true)
                          (Tree.witness (-43 / 64) true))
                        (Tree.witness (-65 / 96) true)))))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-127 / 192) true)
                    (Tree.split
                      (Tree.witness (-133 / 192) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (1 / 8) false)
                          (Tree.witness (-65 / 96) true))
                        (Tree.witness (-131 / 192) true))))
                  (Tree.witness (-11 / 16) true)))
              (Tree.split
                (Tree.witness (23 / 192) false)
                (Tree.witness (-133 / 192) true))))
          (Tree.witness (1 / 8) false))
        (Tree.witness (-65 / 96) true)))
    (Tree.witness (23 / 192) false))

private theorem cover5LLRRRRRRRLRLLRRRRRLRLRLRL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 0 cover5LLRRRRRRRLRLLRRRRRLRLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRRRRLRLRLRRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-59 / 192) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-29 / 96) true)
          (Tree.split
            (Tree.witness (-5 / 16) true)
            (Tree.split
              (Tree.witness (-29 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-65 / 96) true)
                  (Tree.witness (-61 / 192) true))
                (Tree.witness (-7 / 24) true)))))
        (Tree.witness (-1 / 3) true))
      (Tree.witness (-19 / 64) true)))

private theorem cover5LLRRRRRRRLRLLRRRRRLRLRLRRLL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 2 cover5LLRRRRRRRLRLLRRRRRLRLRLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRRRRLRLRLRRLRLLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-19 / 64) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-19 / 64) true)
              (Tree.split
                (Tree.witness (192 / 47) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-65 / 96) true)
                    (Tree.witness (-19 / 64) true))
                  (Tree.split
                    (Tree.witness (-65 / 96) true)
                    (Tree.witness (-19 / 64) true)))))
            (Tree.split
              (Tree.witness (-7 / 24) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-2 / 3) true)
                  (Tree.split
                    (Tree.witness (-131 / 192) true)
                    (Tree.witness (-19 / 64) true)))
                (Tree.witness (-65 / 96) true))))
          (Tree.witness (-59 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-19 / 64) true)
              (Tree.split
                (Tree.witness (-55 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-65 / 96) true)
                    (Tree.witness (-19 / 64) true))
                  (Tree.split
                    (Tree.witness (-43 / 64) true)
                    (Tree.witness (-19 / 64) true)))))
            (Tree.split
              (Tree.witness (-7 / 24) true)
              (Tree.split
                (Tree.witness (1 / 8) false)
                (Tree.witness (-65 / 96) true))))
          (Tree.witness (-59 / 192) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-65 / 96) true)
                    (Tree.witness (-29 / 96) true))
                  (Tree.witness (-55 / 192) true))
                (Tree.witness (-43 / 64) true))
              (Tree.witness (-43 / 64) true))
            (Tree.witness (-65 / 96) true))
          (Tree.witness (-19 / 64) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-7 / 24) true)
                (Tree.witness (-2 / 3) true))
              (Tree.witness (-2 / 3) true))
            (Tree.witness (-43 / 64) true))
          (Tree.witness (-19 / 64) true)))))

private theorem cover5LLRRRRRRRLRLLRRRRRLRLRLRRLRLLLL : Exterior false true false (⟨(-1 / 8), (-7 / 64), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (7 / 16), (15 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-7 / 64), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (7 / 16), (15 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLRRRRRLRLRLRRLRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRRRRLRLRLRRLRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-19 / 64) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-29 / 96) true)
              (Tree.witness (-65 / 96) true))
            (Tree.witness (-65 / 96) true))
          (Tree.witness (-5 / 16) true))
        (Tree.split
          (Tree.witness (23 / 192) false)
          (Tree.witness (-5 / 16) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-2 / 3) true)
          (Tree.witness (-19 / 64) true))
        (Tree.split
          (Tree.witness (23 / 192) false)
          (Tree.witness (-29 / 96) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-11 / 16) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-59 / 192) true)
              (Tree.witness (-65 / 96) true))
            (Tree.witness (-65 / 96) true)))
        (Tree.split
          (Tree.witness (-11 / 16) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-59 / 192) true)
              (Tree.witness (-43 / 64) true))
            (Tree.witness (-43 / 64) true))))))

private theorem cover5LLRRRRRRRLRLLRRRRRLRLRLRRLRLLLR : Exterior false true false (⟨(-7 / 64), (-3 / 32), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (7 / 16), (15 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 64), (-3 / 32), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (7 / 16), (15 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLRRRRRLRLRLRRLRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRRRRLRLRLRRLRLLL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (7 / 16), (15 / 32)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (7 / 16), (15 / 32)⟩ : Box) 0 = (⟨(-1 / 8), (-7 / 64), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (7 / 16), (15 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (7 / 16), (15 / 32)⟩ : Box) 0 = (⟨(-7 / 64), (-3 / 32), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (7 / 16), (15 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (7 / 16), (15 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLRRRRRLRLRLRRLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRRRRLRLRLRRLRLLLR)

private def cover5LLRRRRRRRLRLLRRRRRLRLRLRRLRLLRTree : Tree :=
  (Tree.witness (-5 / 16) true)

private theorem cover5LLRRRRRRRLRLLRRRRRLRLRLRRLRLLR : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (15 / 32), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (15 / 32), (1 / 2)⟩ : Box) 0 cover5LLRRRRRRRLRLLRRRRRLRLRLRRLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRRRRLRLRLRRLRLL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (7 / 16), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (7 / 16), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (7 / 16), (15 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (7 / 16), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (15 / 32), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (7 / 16), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLRRRRRLRLRLRRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRRRRLRLRLRRLRLLR)

private def cover5LLRRRRRRRLRLLRRRRRLRLRLRRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-19 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-19 / 64) true)
                  (Tree.split
                    (Tree.witness (-7 / 24) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-43 / 64) true)
                        (Tree.witness (-19 / 64) true))
                      (Tree.witness (-55 / 192) true))))
                (Tree.witness (23 / 192) false))
              (Tree.witness (-59 / 192) true))
            (Tree.witness (-9 / 32) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-55 / 192) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-131 / 192) true)
                        (Tree.witness (-7 / 24) true))
                      (Tree.split
                        (Tree.witness (-131 / 192) true)
                        (Tree.witness (-7 / 24) true)))
                    (Tree.witness (-65 / 96) true)))
                (Tree.split
                  (Tree.witness (1 / 8) false)
                  (Tree.witness (-131 / 192) true)))
              (Tree.witness (-19 / 64) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-7 / 24) true)
                  (Tree.split
                    (Tree.witness (23 / 192) false)
                    (Tree.witness (-43 / 64) true)))
                (Tree.witness (11 / 96) false))
              (Tree.witness (-19 / 64) true)))))
      (Tree.split
        (Tree.witness (-55 / 192) true)
        (Tree.split
          (Tree.witness (23 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-131 / 192) true)
              (Tree.split
                (Tree.witness (-7 / 24) true)
                (Tree.witness (11 / 96) false)))
            (Tree.witness (11 / 96) false)))))
    (Tree.witness (-5 / 16) true))

private theorem cover5LLRRRRRRRLRLLRRRRRLRLRLRRLRLR : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (27 / 32), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (27 / 32), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 4 cover5LLRRRRRRRLRLLRRRRRLRLRLRRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRRRRLRLRLRRLRL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (27 / 32), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLRRRRRLRLRLRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRRRRLRLRLRRLRLR)

private def cover5LLRRRRRRRLRLLRRRRRLRLRLRRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-29 / 96) true)
                  (Tree.witness (-2 / 3) true))
                (Tree.witness (-43 / 64) true))
              (Tree.witness (-5 / 16) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-29 / 96) true)
                  (Tree.witness (-21 / 32) true))
                (Tree.witness (-2 / 3) true))
              (Tree.witness (-5 / 16) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-65 / 96) true)
              (Tree.witness (-29 / 96) true))
            (Tree.split
              (Tree.witness (-65 / 96) true)
              (Tree.witness (-29 / 96) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-131 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-29 / 96) true)
                  (Tree.witness (-2 / 3) true))
                (Tree.witness (-2 / 3) true)))
            (Tree.split
              (Tree.witness (-65 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-29 / 96) true)
                  (Tree.split
                    (Tree.witness (-7 / 24) true)
                    (Tree.witness (-65 / 96) true)))
                (Tree.split
                  (Tree.witness (-29 / 96) true)
                  (Tree.witness (-65 / 96) true)))))
          (Tree.witness (-43 / 64) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-131 / 192) true)
              (Tree.witness (-59 / 192) true))
            (Tree.split
              (Tree.witness (-131 / 192) true)
              (Tree.witness (-59 / 192) true)))
          (Tree.witness (-65 / 96) true))
        (Tree.witness (-131 / 192) true)))
    (Tree.split
      (Tree.witness (-59 / 192) true)
      (Tree.split
        (Tree.witness (-61 / 192) true)
        (Tree.split
          (Tree.witness (-59 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-65 / 96) true)
              (Tree.witness (-21 / 64) true))
            (Tree.split
              (Tree.witness (-43 / 64) true)
              (Tree.witness (-31 / 96) true)))))))

private theorem cover5LLRRRRRRRLRLLRRRRRLRLRLRRLRRL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (21 / 32), (11 / 16), (13 / 16), (27 / 32), (7 / 16), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (21 / 32), (11 / 16), (13 / 16), (27 / 32), (7 / 16), (1 / 2)⟩ : Box) 4 cover5LLRRRRRRRLRLLRRRRRLRLRLRRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRRRRLRLRLRRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-7 / 24) true)
                (Tree.split
                  (Tree.witness (-29 / 96) true)
                  (Tree.witness (-65 / 96) true)))
              (Tree.witness (-59 / 192) true))
            (Tree.witness (-55 / 192) true))
          (Tree.witness (-192 / 139) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-65 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-29 / 96) true)
                  (Tree.split
                    (Tree.witness (-19 / 64) true)
                    (Tree.witness (-43 / 64) true)))
                (Tree.split
                  (Tree.witness (-29 / 96) true)
                  (Tree.witness (-65 / 96) true))))
            (Tree.split
              (Tree.witness (-43 / 64) true)
              (Tree.split
                (Tree.witness (-7 / 24) true)
                (Tree.split
                  (Tree.witness (-29 / 96) true)
                  (Tree.witness (-2 / 3) true)))))
          (Tree.split
            (Tree.witness (-2 / 3) true)
            (Tree.witness (-192 / 139) false))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-65 / 96) true)
              (Tree.witness (-59 / 192) true))
            (Tree.witness (23 / 192) false))
          (Tree.split
            (Tree.witness (-43 / 64) true)
            (Tree.split
              (Tree.witness (-133 / 192) true)
              (Tree.witness (-19 / 64) true))))
        (Tree.witness (-43 / 64) true)))
    (Tree.split
      (Tree.witness (-59 / 192) true)
      (Tree.split
        (Tree.witness (-61 / 192) true)
        (Tree.split
          (Tree.witness (-59 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-2 / 3) true)
              (Tree.witness (-31 / 96) true))
            (Tree.witness (-19 / 64) true))))))

private theorem cover5LLRRRRRRRLRLLRRRRRLRLRLRRLRRR : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (21 / 32), (11 / 16), (27 / 32), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (21 / 32), (11 / 16), (27 / 32), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 4 cover5LLRRRRRRRLRLLRRRRRLRLRLRRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRRRRLRLRLRRLRR : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (21 / 32), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (21 / 32), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (21 / 32), (11 / 16), (13 / 16), (27 / 32), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (21 / 32), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (21 / 32), (11 / 16), (27 / 32), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (21 / 32), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLRRRRRLRLRLRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRRRRLRLRLRRLRRR)


private theorem cover5LLRRRRRRRLRLLRRRRRLRLRLRRLR : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (21 / 32), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLRRRRRLRLRLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRRRRLRLRLRRLRR)


private theorem cover5LLRRRRRRRLRLLRRRRRLRLRLRRL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLRRRRRLRLRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRRRRLRLRLRRLR)

private def cover5LLRRRRRRRLRLLRRRRRLRLRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-19 / 64) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-59 / 192) true)
              (Tree.split
                (Tree.witness (-7 / 24) true)
                (Tree.witness (-65 / 96) true)))
            (Tree.witness (11 / 96) false))
          (Tree.witness (-21 / 64) true))
        (Tree.split
          (Tree.witness (11 / 96) false)
          (Tree.witness (-31 / 96) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (11 / 96) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-11 / 16) true)
                    (Tree.witness (-59 / 192) true))
                  (Tree.witness (11 / 96) false)))
              (Tree.split
                (Tree.witness (23 / 192) false)
                (Tree.witness (-11 / 16) true)))
            (Tree.witness (7 / 64) false))
          (Tree.split
            (Tree.witness (-59 / 192) true)
            (Tree.split
              (Tree.witness (-31 / 96) true)
              (Tree.split
                (Tree.witness (-59 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-11 / 16) true)
                    (Tree.witness (-21 / 64) true))
                  (Tree.witness (-29 / 96) true))))))
        (Tree.split
          (Tree.witness (7 / 64) false)
          (Tree.witness (-29 / 96) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-131 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-61 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-131 / 192) true)
                    (Tree.witness (-21 / 64) true))
                  (Tree.witness (-19 / 64) true))
                (Tree.witness (-65 / 96) true)))
            (Tree.split
              (Tree.witness (-5 / 16) true)
              (Tree.witness (-131 / 192) true))))
        (Tree.split
          (Tree.witness (-65 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-5 / 16) true)
              (Tree.split
                (Tree.witness (-29 / 96) true)
                (Tree.split
                  (Tree.witness (-43 / 64) true)
                  (Tree.split
                    (Tree.witness (-133 / 192) true)
                    (Tree.witness (-61 / 192) true)))))
            (Tree.split
              (Tree.witness (-59 / 192) true)
              (Tree.witness (-65 / 96) true)))))))

private theorem cover5LLRRRRRRRLRLLRRRRRLRLRLRRR : Exterior false true false (⟨(-3 / 32), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 32), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 1 cover5LLRRRRRRRLRLLRRRRRLRLRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRRRRLRLRLRR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 0 = (⟨(-3 / 32), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLRRRRRLRLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRRRRLRLRLRRR)


private theorem cover5LLRRRRRRRLRLLRRRRRLRLRLR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLRRRRRLRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRRRRLRLRLRR)


private theorem cover5LLRRRRRRRLRLLRRRRRLRLRL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLRRRRRLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRRRRLRLRLR)

private def cover5LLRRRRRRRLRLLRRRRRLRLRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-65 / 96) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-5 / 16) true)
                  (Tree.witness (-21 / 32) true))
                (Tree.witness (-127 / 192) true))
              (Tree.witness (-11 / 32) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 71) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-5 / 16) true)
                    (Tree.witness (-43 / 64) true))
                  (Tree.witness (-65 / 96) true)))
              (Tree.witness (-1 / 3) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1 / 3) true))
            (Tree.witness (-48 / 35) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-21 / 64) true)
                  (Tree.witness (-31 / 48) true))
                (Tree.witness (-21 / 32) true)))
            (Tree.split
              (Tree.witness (-43 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-61 / 192) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-43 / 64) true)
                        (Tree.witness (-1 / 3) true))
                      (Tree.split
                        (Tree.witness (-43 / 64) true)
                        (Tree.witness (-21 / 64) true)))
                    (Tree.witness (-2 / 3) true)))
                (Tree.split
                  (Tree.witness (-5 / 16) true)
                  (Tree.witness (-43 / 64) true)))))
          (Tree.witness (-127 / 192) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-65 / 192) true))
            (Tree.split
              (Tree.witness (-65 / 96) true)
              (Tree.witness (-31 / 96) true)))
          (Tree.witness (-2 / 3) true))
        (Tree.witness (-65 / 96) true))))

private theorem cover5LLRRRRRRRLRLLRRRRRLRLRRL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (11 / 16), (3 / 4), (3 / 4), (13 / 16), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (11 / 16), (3 / 4), (3 / 4), (13 / 16), (3 / 8), (1 / 2)⟩ : Box) 4 cover5LLRRRRRRRLRLLRRRRRLRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRRRRLRLRRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-96 / 71) false)
    (Tree.witness (-45 / 64) true))

private theorem cover5LLRRRRRRRLRLLRRRRRLRLRRRL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (11 / 16), (3 / 4), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (11 / 16), (3 / 4), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 0 cover5LLRRRRRRRLRLLRRRRRLRLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRRRRLRLRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 71) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-59 / 192) true)
                (Tree.witness (-2 / 3) true))
              (Tree.witness (-43 / 64) true)))
          (Tree.witness (-31 / 96) true))
        (Tree.split
          (Tree.witness (-48 / 35) false)
          (Tree.witness (-31 / 96) true)))
      (Tree.witness (-64 / 47) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-2 / 3) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-5 / 16) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-2 / 3) true)
                    (Tree.witness (-31 / 96) true))
                  (Tree.split
                    (Tree.witness (-127 / 192) true)
                    (Tree.witness (-31 / 96) true)))
                (Tree.witness (-48 / 35) false)))
            (Tree.split
              (Tree.witness (-59 / 192) true)
              (Tree.witness (-2 / 3) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 71) false)
            (Tree.witness (-11 / 16) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-5 / 16) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-48 / 35) false)
                    (Tree.witness (-61 / 192) true))
                  (Tree.split
                    (Tree.witness (-48 / 35) false)
                    (Tree.witness (-61 / 192) true)))
                (Tree.witness (-64 / 47) false)))
            (Tree.split
              (Tree.witness (-59 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-11 / 16) true)
                    (Tree.witness (-61 / 192) true))
                  (Tree.split
                    (Tree.witness (-11 / 16) true)
                    (Tree.witness (-61 / 192) true)))
                (Tree.witness (-131 / 192) true))))))
      (Tree.witness (-48 / 35) false)))

private theorem cover5LLRRRRRRRLRLLRRRRRLRLRRRRL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-1 / 4), (11 / 16), (3 / 4), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-1 / 4), (11 / 16), (3 / 4), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 1 cover5LLRRRRRRRLRLLRRRRRLRLRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRRRRLRLRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-43 / 64) true)
          (Tree.witness (-61 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-29 / 96) true)
                (Tree.witness (-131 / 192) true))
              (Tree.witness (-11 / 16) true))
            (Tree.witness (-133 / 192) true))
          (Tree.witness (-5 / 16) true)))
      (Tree.split
        (Tree.witness (-21 / 32) true)
        (Tree.split
          (Tree.witness (-67 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-31 / 96) true)
              (Tree.witness (-65 / 96) true))
            (Tree.witness (-131 / 192) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-43 / 64) true)
        (Tree.split
          (Tree.witness (-45 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-59 / 192) true)
                (Tree.witness (-131 / 192) true))
              (Tree.witness (-11 / 16) true))
            (Tree.witness (-133 / 192) true))))
      (Tree.witness (-67 / 96) true)))

private theorem cover5LLRRRRRRRLRLLRRRRRLRLRRRRR : Exterior false true false (⟨(-3 / 32), (-1 / 16), (-5 / 16), (-1 / 4), (11 / 16), (3 / 4), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 32), (-1 / 16), (-5 / 16), (-1 / 4), (11 / 16), (3 / 4), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 1 cover5LLRRRRRRRLRLLRRRRRLRLRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRRRRLRLRRRR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (11 / 16), (3 / 4), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (11 / 16), (3 / 4), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-1 / 4), (11 / 16), (3 / 4), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (11 / 16), (3 / 4), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 0 = (⟨(-3 / 32), (-1 / 16), (-5 / 16), (-1 / 4), (11 / 16), (3 / 4), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (11 / 16), (3 / 4), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLRRRRRLRLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRRRRLRLRRRRR)


private theorem cover5LLRRRRRRRLRLLRRRRRLRLRRR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (11 / 16), (3 / 4), (13 / 16), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (11 / 16), (3 / 4), (13 / 16), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (11 / 16), (3 / 4), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (11 / 16), (3 / 4), (13 / 16), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (11 / 16), (3 / 4), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (11 / 16), (3 / 4), (13 / 16), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLRRRRRLRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRRRRLRLRRRR)


private theorem cover5LLRRRRRRRLRLLRRRRRLRLRR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (11 / 16), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (11 / 16), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (11 / 16), (3 / 4), (3 / 4), (13 / 16), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (11 / 16), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (11 / 16), (3 / 4), (13 / 16), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (11 / 16), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLRRRRRLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRRRRLRLRRR)


private theorem cover5LLRRRRRRRLRLLRRRRRLRLR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (11 / 16), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLRRRRRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRRRRLRLRR)

public theorem cover5LLRRRRRRRLRLLRRRRRLRLR_checked : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := cover5LLRRRRRRRLRLLRRRRRLRLR

end CFM.Six.PhaseCover
