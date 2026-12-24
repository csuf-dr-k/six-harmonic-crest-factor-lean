module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover1LRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (51 / 64) false)
          (Tree.split
            (Tree.witness (59 / 64) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (25 / 32) false)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (48 / 5) true)
                            (Tree.split
                              (Tree.witness (73 / 96) false)
                              (Tree.witness (-60607241 / 100000000) true)))
                          (Tree.witness (151 / 192) false))
                        (Tree.witness (64 / 7) true))))
                  (Tree.witness (53 / 64) false))
                (Tree.witness (151 / 192) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (37 / 48) false)
                    (Tree.witness (-55 / 96) true))
                  (Tree.witness (157 / 192) false))
                (Tree.witness (149 / 192) false)))))
        (Tree.split
          (Tree.witness (145 / 192) false)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (77 / 96) false)
                  (Tree.split
                    (Tree.witness (45 / 64) false)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.witness (71 / 96) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-37 / 64) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (139 / 192) false))))))
      (Tree.witness (77 / 96) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-25 / 48) true)
            (Tree.witness (25 / 32) false))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-107 / 192) true)
                (Tree.witness (77 / 96) false))
              (Tree.witness (-29 / 48) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (137 / 192) false))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (3 / 4) false)
          (Tree.split
            (Tree.witness (169 / 192) false)
            (Tree.witness (151 / 192) false)))
        (Tree.split
          (Tree.witness (67 / 96) false)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (137 / 192) false))))))

private theorem cover1LRLLL : Exterior true true false (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true true false (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 0 cover1LRLLLTree (by decide +kernel)

private def cover1LRLLRLLLLTree : Tree :=
  (Tree.split
    (Tree.witness (131 / 192) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-67 / 192) true)
            (Tree.split
              (Tree.witness (43 / 64) false)
              (Tree.witness (-79 / 192) true)))
          (Tree.witness (127 / 192) false))
        (Tree.witness (9 / 32) true))
      (Tree.witness (65 / 96) false)))

private theorem cover1LRLLRLLLL : Exterior true true false (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) :=
  check_sound true true false (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 cover1LRLLRLLLLTree (by decide +kernel)

private def cover1LRLLRLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (17 / 24) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 13) true)
                (Tree.split
                  (Tree.witness (139 / 192) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (64 / 31) false)
                        (Tree.witness (192 / 23) true))
                      (Tree.witness (192 / 25) true))
                    (Tree.witness (64 / 31) false))))
              (Tree.witness (192 / 25) true))
            (Tree.split
              (Tree.split
                (Tree.witness (8) true)
                (Tree.split
                  (Tree.witness (17 / 24) false)
                  (Tree.witness (48 / 7) true)))
              (Tree.witness (192 / 23) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 23) false)
              (Tree.split
                (Tree.witness (2) false)
                (Tree.split
                  (Tree.witness (65 / 96) false)
                  (Tree.witness (2) false))))
            (Tree.split
              (Tree.split
                (Tree.witness (2) false)
                (Tree.split
                  (Tree.witness (133 / 192) false)
                  (Tree.witness (192 / 95) false)))
              (Tree.split
                (Tree.witness (48 / 7) true)
                (Tree.split
                  (Tree.witness (127 / 192) false)
                  (Tree.witness (32 / 5) true)))))))
      (Tree.split
        (Tree.witness (65 / 96) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (45 / 64) false)
                  (Tree.split
                    (Tree.witness (3 / 4) false)
                    (Tree.witness (96 / 47) false)))
                (Tree.witness (23 / 32) false))
              (Tree.witness (137 / 192) false))
            (Tree.witness (47 / 64) false))
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 31) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (21 / 32) false)
                  (Tree.witness (192 / 97) false))
                (Tree.witness (127 / 192) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (21 / 32) false)
                  (Tree.witness (192 / 97) false))
                (Tree.witness (2 / 3) false))
              (Tree.witness (43 / 64) false))))))
    (Tree.split
      (Tree.split
        (Tree.witness (65 / 96) false)
        (Tree.split
          (Tree.witness (139 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 13) true)
                (Tree.witness (11 / 16) false))
              (Tree.witness (43 / 64) false))
            (Tree.witness (48 / 7) true))))
      (Tree.witness (11 / 16) false)))

private theorem cover1LRLLRLLLRLL : Exterior true true false (⟨(-1), (-3 / 4), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) :=
  check_sound true true false (⟨(-1), (-3 / 4), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 1 cover1LRLLRLLLRLLTree (by decide +kernel)

private def cover1LRLLRLLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (133 / 192) false)
        (Tree.split
          (Tree.witness (96 / 13) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (67 / 96) false)
                    (Tree.witness (-89 / 192) true))
                  (Tree.witness (32 / 5) true))
                (Tree.split
                  (Tree.witness (-89 / 192) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (48 / 25) false)
                      (Tree.witness (-25 / 48) true))
                    (Tree.witness (48 / 25) false))))
              (Tree.split
                (Tree.witness (96 / 13) true)
                (Tree.split
                  (Tree.witness (125 / 192) false)
                  (Tree.witness (48 / 7) true))))
            (Tree.split
              (Tree.witness (-95 / 192) true)
              (Tree.witness (192 / 29) true)))))
      (Tree.split
        (Tree.witness (127 / 192) false)
        (Tree.split
          (Tree.witness (23 / 32) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-91 / 192) true)
                  (Tree.witness (-1 / 2) true))
                (Tree.witness (125 / 192) false))
              (Tree.witness (127 / 192) false))
            (Tree.witness (2 / 3) false)))))
    (Tree.witness (45 / 64) false))

private theorem cover1LRLLRLLLRLR : Exterior true true false (⟨(-3 / 4), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) :=
  check_sound true true false (⟨(-3 / 4), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 1 cover1LRLLRLLLRLRTree (by decide +kernel)


private theorem cover1LRLLRLLLRL : Exterior true true false (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 0 = (⟨(-1), (-3 / 4), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 0 = (⟨(-3 / 4), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover1LRLLRLLLRLL) (hr.symm ▸ cover1LRLLRLLLRLR)

private def cover1LRLLRLLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-77 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (7 / 24) true)
                  (Tree.witness (48 / 25) false))
                (Tree.witness (125 / 192) false)))
            (Tree.split
              (Tree.witness (-7 / 16) true)
              (Tree.witness (127 / 192) false)))
          (Tree.witness (-41 / 96) true))
        (Tree.witness (192 / 103) false))
      (Tree.split
        (Tree.split
          (Tree.witness (41 / 64) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-85 / 192) true)
              (Tree.witness (1 / 4) true))
            (Tree.witness (-83 / 192) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (48 / 25) false)
            (Tree.split
              (Tree.witness (48 / 25) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (121 / 192) false)
                  (Tree.witness (48 / 25) false))
                (Tree.witness (121 / 192) false))))
          (Tree.witness (16 / 9) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (31 / 48) false)
          (Tree.witness (9 / 32) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 17) false)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (21 / 32) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 17) true)
                (Tree.split
                  (Tree.witness (121 / 192) false)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (121 / 192) false))))
          (Tree.split
            (Tree.witness (16 / 9) false)
            (Tree.split
              (Tree.witness (192 / 107) false)
              (Tree.split
                (Tree.witness (96 / 55) false)
                (Tree.split
                  (Tree.witness (47 / 192) true)
                  (Tree.witness (25000000 / 5300587) true)))))))
      (Tree.split
        (Tree.witness (17 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (17 / 64) true)
                  (Tree.witness (192 / 101) false))
                (Tree.witness (5 / 8) false))
              (Tree.witness (17 / 64) true))
            (Tree.witness (61 / 96) false))
          (Tree.split
            (Tree.split
              (Tree.witness (16 / 9) false)
              (Tree.witness (11 / 48) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (49 / 192) true)
                  (Tree.witness (96 / 53) false))
                (Tree.witness (39 / 64) false))
              (Tree.witness (1 / 4) true)))))))

private theorem cover1LRLLRLLLRRL : Exterior true true false (⟨(-1), (-3 / 4), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) :=
  check_sound true true false (⟨(-1), (-3 / 4), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 1 cover1LRLLRLLLRRLTree (by decide +kernel)

private def cover1LRLLRLLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-41 / 96) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-89 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (65 / 96) false)
                    (Tree.witness (-29 / 64) true))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (41 / 64) false)
                  (Tree.witness (24 / 13) false))))
            (Tree.witness (-85 / 192) true))
          (Tree.witness (-15 / 32) true)))
      (Tree.split
        (Tree.witness (59 / 96) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-47 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (59 / 96) false)
                  (Tree.split
                    (Tree.witness (41 / 64) false)
                    (Tree.witness (64 / 35) false)))
                (Tree.witness (59 / 96) false)))
            (Tree.witness (-47 / 96) true))
          (Tree.witness (-23 / 48) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (121 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (21 / 32) false))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (192 / 35) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 55) false)
                (Tree.split
                  (Tree.witness (-7 / 16) true)
                  (Tree.witness (16 / 9) false)))
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (5 / 8) false)))
            (Tree.split
              (Tree.witness (-11 / 24) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (115 / 192) false))))))
      (Tree.witness (61 / 96) false)))

private theorem cover1LRLLRLLLRRR : Exterior true true false (⟨(-3 / 4), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) :=
  check_sound true true false (⟨(-3 / 4), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 1 cover1LRLLRLLLRRRTree (by decide +kernel)


private theorem cover1LRLLRLLLRR : Exterior true true false (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 0 = (⟨(-1), (-3 / 4), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 0 = (⟨(-3 / 4), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 0 (hl.symm ▸ cover1LRLLRLLLRRL) (hr.symm ▸ cover1LRLLRLLLRRR)


private theorem cover1LRLLRLLLR : Exterior true true false (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover1LRLLRLLLRL) (hr.symm ▸ cover1LRLLRLLLRR)


private theorem cover1LRLLRLLL : Exterior true true false (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover1LRLLRLLLL) (hr.symm ▸ cover1LRLLRLLLR)

private def cover1LRLLRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (125 / 192) false)
    (Tree.split
      (Tree.witness (133 / 192) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (115 / 192) false)
              (Tree.split
                (Tree.witness (121 / 192) false)
                (Tree.split
                  (Tree.witness (24 / 13) false)
                  (Tree.witness (29 / 48) false))))
            (Tree.witness (37 / 64) false))
          (Tree.witness (29 / 48) false))
        (Tree.witness (115 / 192) false))))

private theorem cover1LRLLRLLR : Exterior true true false (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true true false (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) 3 cover1LRLLRLLRTree (by decide +kernel)


private theorem cover1LRLLRLL : Exterior true true false (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover1LRLLRLLL) (hr.symm ▸ cover1LRLLRLLR)

private def cover1LRLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (125 / 192) false)
      (Tree.split
        (Tree.witness (65 / 96) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (49 / 192) true)
                (Tree.split
                  (Tree.witness (41 / 64) false)
                  (Tree.split
                    (Tree.witness (23 / 96) true)
                    (Tree.witness (31 / 48) false))))
              (Tree.witness (17 / 64) true))
            (Tree.witness (29 / 48) false))
          (Tree.witness (59 / 96) false))))
    (Tree.witness (121 / 192) false))

private theorem cover1LRLLRLR : Exterior true true false (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true true false (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 cover1LRLLRLRTree (by decide +kernel)


private theorem cover1LRLLRL : Exterior true true false (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover1LRLLRLL) (hr.symm ▸ cover1LRLLRLR)

private def cover1LRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (11 / 16) false)
          (Tree.split
            (Tree.witness (127 / 192) false)
            (Tree.witness (-71 / 192) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (11 / 16) false)
                  (Tree.witness (-31 / 64) true))
                (Tree.split
                  (Tree.witness (125 / 192) false)
                  (Tree.witness (-17 / 32) true)))
              (Tree.witness (45 / 64) false))
            (Tree.split
              (Tree.witness (-33 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (65 / 96) false)
                  (Tree.split
                    (Tree.witness (-37 / 64) true)
                    (Tree.witness (-95 / 192) true)))
                (Tree.witness (17 / 24) false))))
          (Tree.split
            (Tree.split
              (Tree.witness (-15 / 32) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (39 / 64) false)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-85 / 192) true)))
                (Tree.witness (115 / 192) false)))
            (Tree.witness (-11 / 24) true))))
      (Tree.split
        (Tree.witness (31 / 48) false)
        (Tree.split
          (Tree.split
            (Tree.witness (21 / 32) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-109 / 192) true)
                (Tree.witness (61 / 96) false))
              (Tree.witness (125 / 192) false)))
          (Tree.witness (7 / 12) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (31 / 48) false)
        (Tree.split
          (Tree.witness (131 / 192) false)
          (Tree.witness (39 / 64) false)))
      (Tree.witness (59 / 96) false)))

private theorem cover1LRLLRR : Exterior true true false (⟨(-1 / 2), (0), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true true false (⟨(-1 / 2), (0), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 cover1LRLLRRTree (by decide +kernel)


private theorem cover1LRLLR : Exterior true true false (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(-1 / 2), (0), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover1LRLLRL) (hr.symm ▸ cover1LRLLRR)


private theorem cover1LRLL : Exterior true true false (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover1LRLLL) (hr.symm ▸ cover1LRLLR)

public theorem cover1LRLL_checked : Exterior true true false (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) := cover1LRLL
private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (24 / 5) true)
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.witness (15679283 / 100000000) false)))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRRLL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (15 / 32), (31 / 64), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (15 / 32), (31 / 64), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 3 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRRLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRRLRLL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) 0 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRRLRLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRRLRLRLLLTree : Tree :=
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
          (Tree.witness (24 / 5) true))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRRLRLRLLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-13 / 32), (-51 / 128), (31 / 64), (63 / 128), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-13 / 32), (-51 / 128), (31 / 64), (63 / 128), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 3 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRRLRLRLLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRRLRLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-17 / 64) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-17 / 64) true)))
            (Tree.witness (-29 / 48) true))
          (Tree.witness (-115 / 192) true))
        (Tree.witness (-29 / 48) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-115 / 192) true)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-1638027 / 6250000) true)))))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-17 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true)))))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.witness (15679283 / 100000000) false))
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
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-60607241 / 100000000) true)))
                  (Tree.witness (-115 / 192) true))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-60607241 / 100000000) true)))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-1638027 / 6250000) true)))))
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
              (Tree.witness (15679283 / 100000000) false)))))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRRLRLRLLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 3 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRRLRLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRRLRLRLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-13 / 32), (-51 / 128), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-13 / 32), (-51 / 128), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 2 = (⟨(-11 / 64), (-21 / 128), (-13 / 32), (-51 / 128), (31 / 64), (63 / 128), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-13 / 32), (-51 / 128), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 2 = (⟨(-11 / 64), (-21 / 128), (-13 / 32), (-51 / 128), (63 / 128), (1 / 2), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-13 / 32), (-51 / 128), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRRLRLRLLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRRLRLRLLR)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRRLRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (25000000 / 5300587) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (25000000 / 5300587) true))))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (-29 / 48) true)
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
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
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.witness (15679283 / 100000000) false)))))
            (Tree.witness (24 / 5) true))))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRRLRLRLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-51 / 128), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-51 / 128), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 2 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRRLRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRRLRLRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 1 = (⟨(-11 / 64), (-21 / 128), (-13 / 32), (-51 / 128), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 1 = (⟨(-11 / 64), (-21 / 128), (-51 / 128), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRRLRLRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRRLRLRLR)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRRLRLRRTree : Tree :=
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
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (15679283 / 100000000) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRRLRLRR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 1 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRRLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRRLRLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 0 = (⟨(-11 / 64), (-21 / 128), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 0 = (⟨(-21 / 128), (-5 / 32), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRRLRLRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRRLRLRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRRLRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (1 / 4)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (1 / 4)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRRLRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRRLRLR)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRRLRRTree : Tree :=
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
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-1638027 / 6250000) true))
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
                        (Tree.witness (-17 / 64) true))
                      (Tree.witness (15679283 / 100000000) false)))
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (15679283 / 100000000) false))))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false))))
      (Tree.witness (15679283 / 100000000) false)))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRRLRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 4 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRRLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (35 / 64), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (35 / 64), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRRLRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRRLRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 2 = (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (15 / 32), (31 / 64), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 2 = (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRRLR)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (25000000 / 5300587) true))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (24 / 5) true)
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-60607241 / 100000000) true))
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

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 2 cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 1 = (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 1 = (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRRR)

public theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRR_checked : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) := cover5LLRRRRRLRLRLRLLLLRLRRRRLRLRRRRR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      Tree.localLeaf
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              Tree.localLeaf
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRLLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (73 / 128), (147 / 256), (1 / 4), (65 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (73 / 128), (147 / 256), (1 / 4), (65 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.split
            Tree.localLeaf
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            Tree.localLeaf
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
          (Tree.split
            (Tree.split
              Tree.localLeaf
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              Tree.localLeaf
              (Tree.witness (-60607241 / 100000000) true))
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
                        (Tree.witness (-60607241 / 100000000) true))
                      (Tree.witness (25000000 / 5300587) true))))
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.split
            (Tree.split
              Tree.localLeaf
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true)))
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
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.witness (25000000 / 5300587) true))
                        (Tree.witness (-60607241 / 100000000) true))
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (15679283 / 100000000) false))
                      (Tree.witness (-1638027 / 6250000) true))))
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (25000000 / 5300587) true)))))))))
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (25000000 / 5300587) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRLLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (73 / 128), (147 / 256), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (73 / 128), (147 / 256), (1 / 4), (33 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (73 / 128), (147 / 256), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (73 / 128), (147 / 256), (1 / 4), (33 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (73 / 128), (147 / 256), (1 / 4), (33 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          Tree.localLeaf
          (Tree.witness (15679283 / 100000000) false)))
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
          (Tree.witness (15679283 / 100000000) false))))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRLRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (1 / 4), (65 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (1 / 4), (65 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      Tree.localLeaf
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRLRRLLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (65 / 128), (261 / 512), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (65 / 128), (261 / 512), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRLRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRLRRLLRLTree : Tree :=
  (Tree.split
    Tree.localLeaf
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
              (Tree.witness (25000000 / 5300587) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRLRRLLRL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (261 / 512), (131 / 256), (147 / 256), (295 / 512), (65 / 256), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (261 / 512), (131 / 256), (147 / 256), (295 / 512), (65 / 256), (33 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRLRRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRLRRLLRRLTree : Tree :=
  (Tree.split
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
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-1638027 / 6250000) true)))))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false)))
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
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (15679283 / 100000000) false)
                            (Tree.split
                              (Tree.witness (25000000 / 5300587) true)
                              (Tree.witness (15679283 / 100000000) false)))
                          (Tree.witness (25000000 / 5300587) true))
                        (Tree.witness (15679283 / 100000000) false))
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (15679283 / 100000000) false)))))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (15679283 / 100000000) false))))))
          (Tree.witness (15679283 / 100000000) false))))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRLRRLLRRL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (261 / 512), (131 / 256), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (261 / 512), (131 / 256), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRLRRLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRLRRLLRRRTree : Tree :=
  (Tree.split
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
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (15679283 / 100000000) false)))))
            (Tree.witness (-1638027 / 6250000) true)))))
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
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-1638027 / 6250000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRLRRLLRRR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (261 / 512), (131 / 256), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (261 / 512), (131 / 256), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRLRRLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRLRRLLRR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (261 / 512), (131 / 256), (295 / 512), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (261 / 512), (131 / 256), (295 / 512), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (261 / 512), (131 / 256), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (261 / 512), (131 / 256), (295 / 512), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (261 / 512), (131 / 256), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (261 / 512), (131 / 256), (295 / 512), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRLRRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRLRRLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRLRRLLR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (261 / 512), (131 / 256), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (261 / 512), (131 / 256), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 3 = (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (261 / 512), (131 / 256), (147 / 256), (295 / 512), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (261 / 512), (131 / 256), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 3 = (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (261 / 512), (131 / 256), (295 / 512), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (261 / 512), (131 / 256), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRLRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRLRRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRLRRLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 2 = (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (65 / 128), (261 / 512), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 2 = (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (261 / 512), (131 / 256), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRLRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRLRRLRTree : Tree :=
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
            (Tree.witness (25000000 / 5300587) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRLRRLR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRLRRL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 1 = (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 1 = (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRLRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRLRRRTree : Tree :=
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
          (Tree.split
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
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.split
                            (Tree.witness (25000000 / 5300587) true)
                            (Tree.witness (15679283 / 100000000) false)))
                        (Tree.witness (25000000 / 5300587) true)))
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true)))))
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
                  (Tree.witness (15679283 / 100000000) false))))))
        (Tree.witness (15679283 / 100000000) false)))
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
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (25000000 / 5300587) true))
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
            (Tree.witness (15679283 / 100000000) false))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRLRRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRLRR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 0 = (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 0 = (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) 3 = (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (73 / 128), (147 / 256), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) 3 = (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRLR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRL_checked : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRL
private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-50000000 / 38852541) false)))
            (Tree.witness (15679283 / 100000000) false))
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
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (15679283 / 100000000) false)))))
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
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.witness (-50000000 / 38852541) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (-50000000 / 38852541) false))
                        (Tree.witness (25000000 / 5300587) true))))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-48 / 37) false))))
            (Tree.witness (15679283 / 100000000) false)))))
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (25000000 / 5300587) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLLLLL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-3 / 8), (-23 / 64), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-3 / 8), (-23 / 64), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLLLLRTree : Tree :=
  (Tree.split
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
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (15679283 / 100000000) false)))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (15679283 / 100000000) false))))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (15679283 / 100000000) false)))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLLLLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-23 / 64), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-23 / 64), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLLLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) 0 = (⟨(-3 / 16), (-23 / 128), (-3 / 8), (-23 / 64), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) 0 = (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-23 / 64), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLLLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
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
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.witness (25000000 / 5300587) true)))
                      (Tree.witness (25000000 / 5300587) true))))
                (Tree.witness (25000000 / 5300587) true))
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
                      (Tree.witness (-1638027 / 6250000) true))))
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (25000000 / 5300587) true))))
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 41) true)
        (Tree.split
          (Tree.split
            (Tree.split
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
                    (Tree.witness (15679283 / 100000000) false))))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLLLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (1 / 4), (9 / 32)⟩ : Box) 4 = (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (1 / 4), (9 / 32)⟩ : Box) 4 = (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (1 / 4), (9 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLLRTree : Tree :=
  (Tree.split
    (Tree.witness (15679283 / 100000000) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (-25 / 96) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (5 / 32) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (-1638027 / 6250000) true)))
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (25000000 / 5300587) true)))))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (5 / 32) false)
              (Tree.witness (25000000 / 5300587) true)))))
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
            (Tree.witness (15679283 / 100000000) false))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (1 / 2), (33 / 64), (39 / 64), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (1 / 2), (33 / 64), (39 / 64), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (1 / 2), (33 / 64), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (1 / 2), (33 / 64), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 3 = (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (1 / 2), (33 / 64), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 3 = (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (1 / 2), (33 / 64), (39 / 64), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (1 / 2), (33 / 64), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLLR)

public theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLL_checked : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (1 / 2), (33 / 64), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLL
private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.split
            (Tree.witness (-64 / 49) false)
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 43) true)
                  (Tree.split
                    (Tree.witness (-64 / 49) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-64 / 49) false)))))
        (Tree.witness (-192 / 145) false))
      (Tree.witness (-48 / 37) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 49) false)
          (Tree.witness (192 / 43) true))
        (Tree.split
          (Tree.witness (-64 / 49) false)
          (Tree.split
            (Tree.witness (-96 / 73) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 43) true)
                  (Tree.witness (-192 / 145) false))
                (Tree.witness (-64 / 49) false))
              (Tree.witness (192 / 43) true)))))
      (Tree.witness (-48 / 37) false)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLLLLLTree : Tree :=
  (Tree.witness (-96 / 73) false)

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLLLLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-121 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-53 / 192) true)
              (Tree.witness (-64 / 49) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-121 / 192) true)
                  (Tree.witness (-53 / 192) true))
                (Tree.split
                  (Tree.witness (-96 / 73) false)
                  (Tree.witness (-53 / 192) true)))
              (Tree.witness (-64 / 49) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-121 / 192) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-121 / 192) true)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.split
                (Tree.witness (-121 / 192) true)
                (Tree.witness (-96 / 73) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (-121 / 192) true)
                (Tree.split
                  (Tree.witness (-41 / 64) true)
                  (Tree.witness (-53 / 192) true)))
              (Tree.witness (-61 / 96) true)))))
      (Tree.split
        (Tree.witness (-96 / 73) false)
        (Tree.split
          (Tree.witness (-192 / 145) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-13 / 48) true)
              (Tree.witness (-96 / 73) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-41 / 64) true)
                  (Tree.witness (-53 / 192) true))
                (Tree.split
                  (Tree.witness (-61 / 96) true)
                  (Tree.witness (-53 / 192) true)))
              (Tree.witness (-61 / 96) true))))))
    (Tree.witness (-64 / 49) false))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLLLLRL : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (9 / 16), (37 / 64), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (9 / 16), (37 / 64), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-41 / 64) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 145) false)
                      (Tree.witness (-61 / 96) true))
                    (Tree.witness (-61 / 96) true)))
                (Tree.split
                  (Tree.witness (-41 / 64) true)
                  (Tree.split
                    (Tree.witness (-96 / 73) false)
                    (Tree.witness (-121 / 192) true))))
              (Tree.witness (-61 / 96) true))
            (Tree.witness (-61 / 96) true))
          (Tree.witness (-61 / 96) true)))
      (Tree.split
        (Tree.witness (-31 / 48) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-61 / 96) true)
                  (Tree.split
                    (Tree.witness (-96 / 73) false)
                    (Tree.split
                      (Tree.witness (-192 / 145) false)
                      (Tree.witness (-61 / 96) true))))
                (Tree.witness (-192 / 145) false))
              (Tree.witness (-121 / 192) true))
            (Tree.witness (-121 / 192) true))
          (Tree.witness (-61 / 96) true))))
    (Tree.witness (-41 / 64) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLLLLRR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (9 / 16), (37 / 64), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (9 / 16), (37 / 64), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLLLLR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) := by
  have hl : left (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) 1 = (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (9 / 16), (37 / 64), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) 1 = (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (9 / 16), (37 / 64), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLLLL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) 0 = (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) 0 = (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLLLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLLLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-53 / 192) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.witness (32 / 7) true))
            (Tree.split
              (Tree.witness (-53 / 192) true)
              (Tree.witness (192 / 43) true)))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 73) false)
            (Tree.split
              (Tree.witness (-53 / 192) true)
              (Tree.split
                (Tree.witness (192 / 43) true)
                (Tree.witness (-96 / 73) false))))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 49) false)
          (Tree.witness (-9 / 32) true))
        (Tree.witness (-192 / 145) false))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLLLRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (21 / 32), (43 / 64), (21 / 64), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (21 / 32), (43 / 64), (21 / 64), (11 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLLLRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-9 / 32) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 73) false)
          (Tree.split
            (Tree.witness (-9 / 32) true)
            (Tree.split
              (Tree.witness (-53 / 192) true)
              (Tree.witness (-121 / 192) true))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 73) false)
          (Tree.split
            (Tree.witness (-9 / 32) true)
            (Tree.split
              (Tree.witness (-53 / 192) true)
              (Tree.witness (-64 / 49) false))))
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLLLRRL : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (9 / 16), (37 / 64), (21 / 32), (43 / 64), (21 / 64), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (9 / 16), (37 / 64), (21 / 32), (43 / 64), (21 / 64), (11 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-9 / 32) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 73) false)
                  (Tree.witness (-121 / 192) true))
                (Tree.witness (-55 / 192) true))
              (Tree.split
                (Tree.witness (-96 / 73) false)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.witness (192 / 43) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-53 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-61 / 96) true)
                (Tree.witness (-55 / 192) true))
              (Tree.split
                (Tree.witness (-61 / 96) true)
                (Tree.witness (-9 / 32) true))))
          (Tree.split
            (Tree.witness (192 / 43) true)
            (Tree.witness (-121 / 192) true))))
      (Tree.witness (-55 / 192) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-9 / 32) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 73) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-53 / 192) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 43) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 43) true)
                  (Tree.split
                    (Tree.witness (-13 / 48) true)
                    (Tree.witness (192 / 43) true)))
                (Tree.witness (-9 / 32) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-121 / 192) true)
                (Tree.witness (-53 / 192) true))
              (Tree.split
                (Tree.witness (-96 / 73) false)
                (Tree.witness (-53 / 192) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (-53 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-61 / 96) true)
                (Tree.witness (-9 / 32) true))
              (Tree.split
                (Tree.witness (-121 / 192) true)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-121 / 192) true)
                (Tree.witness (-53 / 192) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-53 / 192) true)
                      (Tree.witness (-61 / 96) true))
                    (Tree.witness (-61 / 96) true))
                  (Tree.witness (-61 / 96) true))
                (Tree.witness (-53 / 192) true)))
            (Tree.split
              (Tree.witness (-121 / 192) true)
              (Tree.split
                (Tree.witness (-41 / 64) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-9 / 32) true)
                    (Tree.witness (-61 / 96) true))
                  (Tree.witness (-61 / 96) true)))))))
      (Tree.witness (-55 / 192) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLLLRRRL : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (9 / 16), (73 / 128), (21 / 32), (43 / 64), (21 / 64), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (9 / 16), (73 / 128), (21 / 32), (43 / 64), (21 / 64), (11 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLLLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-96 / 73) false)
        (Tree.witness (-121 / 192) true))
      (Tree.split
        (Tree.witness (-9 / 32) true)
        (Tree.split
          (Tree.witness (-55 / 192) true)
          (Tree.split
            (Tree.witness (-9 / 32) true)
            (Tree.split
              (Tree.witness (-121 / 192) true)
              (Tree.split
                (Tree.witness (-41 / 64) true)
                (Tree.witness (-55 / 192) true)))))))
    (Tree.split
      (Tree.split
        (Tree.witness (-96 / 73) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-121 / 192) true)
              (Tree.witness (-192 / 145) false))
            (Tree.witness (-41 / 64) true))
          (Tree.witness (-41 / 64) true)))
      (Tree.split
        (Tree.witness (-9 / 32) true)
        (Tree.split
          (Tree.witness (-55 / 192) true)
          (Tree.split
            (Tree.witness (-9 / 32) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-61 / 96) true)
                (Tree.witness (-55 / 192) true))
              (Tree.split
                (Tree.witness (-61 / 96) true)
                (Tree.witness (-55 / 192) true))))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLLLRRRR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (73 / 128), (37 / 64), (21 / 32), (43 / 64), (21 / 64), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (73 / 128), (37 / 64), (21 / 32), (43 / 64), (21 / 64), (11 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLLLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLLLRRR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (9 / 16), (37 / 64), (21 / 32), (43 / 64), (21 / 64), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (9 / 16), (37 / 64), (21 / 32), (43 / 64), (21 / 64), (11 / 32)⟩ : Box) 2 = (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (9 / 16), (73 / 128), (21 / 32), (43 / 64), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (9 / 16), (37 / 64), (21 / 32), (43 / 64), (21 / 64), (11 / 32)⟩ : Box) 2 = (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (73 / 128), (37 / 64), (21 / 32), (43 / 64), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (9 / 16), (37 / 64), (21 / 32), (43 / 64), (21 / 64), (11 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLLLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLLLRR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (21 / 32), (43 / 64), (21 / 64), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (21 / 32), (43 / 64), (21 / 64), (11 / 32)⟩ : Box) 1 = (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (9 / 16), (37 / 64), (21 / 32), (43 / 64), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (21 / 32), (43 / 64), (21 / 64), (11 / 32)⟩ : Box) 1 = (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (9 / 16), (37 / 64), (21 / 32), (43 / 64), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (21 / 32), (43 / 64), (21 / 64), (11 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLLLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (21 / 32), (43 / 64), (21 / 64), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (21 / 32), (43 / 64), (21 / 64), (11 / 32)⟩ : Box) 0 = (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (21 / 32), (43 / 64), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (21 / 32), (43 / 64), (21 / 64), (11 / 32)⟩ : Box) 0 = (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (21 / 32), (43 / 64), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (21 / 32), (43 / 64), (21 / 64), (11 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLLL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (21 / 32), (43 / 64), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (21 / 32), (43 / 64), (5 / 16), (11 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (21 / 32), (43 / 64), (5 / 16), (11 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (21 / 32), (43 / 64), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (21 / 32), (43 / 64), (5 / 16), (11 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-64 / 49) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 49) false)
            (Tree.split
              (Tree.witness (-96 / 73) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.witness (-96 / 73) false))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-61 / 96) true)
                      (Tree.witness (-53 / 192) true))
                    (Tree.split
                      (Tree.witness (-121 / 192) true)
                      (Tree.witness (-1638027 / 6250000) true)))
                  (Tree.witness (-96 / 73) false)))))
          (Tree.split
            (Tree.witness (7 / 48) false)
            (Tree.split
              (Tree.witness (-96 / 73) false)
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.split
                  (Tree.witness (9 / 64) false)
                  (Tree.witness (-64 / 49) false))))))
        (Tree.witness (-64 / 49) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-41 / 64) true)
            (Tree.split
              (Tree.witness (-96 / 73) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-31 / 48) true)
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-53 / 192) true)
                            (Tree.witness (-61 / 96) true))
                          (Tree.witness (-61 / 96) true))
                        (Tree.witness (-61 / 96) true)))
                    (Tree.split
                      (Tree.witness (-41 / 64) true)
                      (Tree.split
                        (Tree.witness (-192 / 145) false)
                        (Tree.witness (-61 / 96) true))))
                  (Tree.witness (-41 / 64) true))
                (Tree.witness (-41 / 64) true))))
          (Tree.split
            (Tree.witness (-41 / 64) true)
            (Tree.split
              (Tree.witness (-96 / 73) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (7 / 48) false)
                  (Tree.witness (-61 / 96) true))
                (Tree.witness (-61 / 96) true)))))
        (Tree.witness (-121 / 192) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLLRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (5 / 16), (21 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (5 / 16), (21 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLLRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-53 / 192) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 73) false)
            (Tree.split
              (Tree.witness (-53 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-96 / 73) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-13 / 48) true))
                (Tree.witness (-96 / 73) false))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (-192 / 145) false)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.witness (-96 / 73) false)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLLRRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLLRRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.split
        (Tree.witness (-96 / 73) false)
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.witness (-13 / 48) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLLRRRL : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLLRRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-53 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 145) false)
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.split
                    (Tree.witness (192 / 43) true)
                    (Tree.witness (-121 / 192) true))))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 145) false)
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.split
                    (Tree.witness (-13 / 48) true)
                    (Tree.witness (-96 / 73) false))))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 73) false)
              (Tree.witness (-53 / 192) true))
            (Tree.witness (-192 / 145) false))))
      (Tree.split
        (Tree.split
          (Tree.witness (-53 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.witness (-61 / 96) true))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-13 / 48) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.witness (-61 / 96) true))
                (Tree.witness (-61 / 96) true))
              (Tree.witness (-53 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-121 / 192) true)
                      (Tree.split
                        (Tree.witness (-41 / 64) true)
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.witness (-61 / 96) true)))
                (Tree.witness (-121 / 192) true))
              (Tree.witness (-9 / 32) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-41 / 64) true)
              (Tree.split
                (Tree.witness (-53 / 192) true)
                (Tree.witness (-121 / 192) true)))
            (Tree.split
              (Tree.witness (-61 / 96) true)
              (Tree.witness (-13 / 48) true))))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLLRRRRLL : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (9 / 16), (73 / 128), (43 / 64), (87 / 128), (21 / 64), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (9 / 16), (73 / 128), (43 / 64), (87 / 128), (21 / 64), (11 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLLRRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLLRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-53 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-13 / 48) true)
                    (Tree.witness (-96 / 73) false))))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-13 / 48) true))
          (Tree.witness (-192 / 145) false)))
      (Tree.split
        (Tree.witness (-13 / 48) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.split
                    (Tree.witness (-13 / 48) true)
                    (Tree.witness (-61 / 96) true)))
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.witness (-61 / 96) true)))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-13 / 48) true)
                    (Tree.witness (-192 / 145) false)))
                (Tree.witness (9 / 64) false))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-61 / 96) true)
              (Tree.witness (-53 / 192) true))
            (Tree.split
              (Tree.witness (-192 / 145) false)
              (Tree.witness (-53 / 192) true))))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLLRRRRLR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (9 / 16), (73 / 128), (87 / 128), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (9 / 16), (73 / 128), (87 / 128), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLLRRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLLRRRRL : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (9 / 16), (73 / 128), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (9 / 16), (73 / 128), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) 3 = (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (9 / 16), (73 / 128), (43 / 64), (87 / 128), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (9 / 16), (73 / 128), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) 3 = (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (9 / 16), (73 / 128), (87 / 128), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (9 / 16), (73 / 128), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLLRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLLRRRRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLLRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-192 / 145) false)
      (Tree.witness (-53 / 192) true))
    (Tree.split
      (Tree.witness (-96 / 73) false)
      (Tree.witness (-53 / 192) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLLRRRRR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (73 / 128), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (73 / 128), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLLRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLLRRRR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) 2 = (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (9 / 16), (73 / 128), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) 2 = (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (73 / 128), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLLRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLLRRR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) 1 = (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) 1 = (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLLRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) 0 = (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) 0 = (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (21 / 32), (43 / 64), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLRTree : Tree :=
  (Tree.witness (-192 / 145) false)

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (37 / 64), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (37 / 64), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 2 = (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 2 = (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (37 / 64), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 145) false)
        (Tree.witness (-41 / 64) true))
      (Tree.witness (-41 / 64) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 43) true)
          (Tree.split
            (Tree.witness (192 / 43) true)
            (Tree.split
              (Tree.witness (-64 / 49) false)
              (Tree.witness (192 / 43) true))))
        (Tree.witness (32 / 7) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 43) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 43) true)
                    (Tree.witness (-41 / 64) true))
                  (Tree.witness (-41 / 64) true)))
              (Tree.witness (192 / 43) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-41 / 64) true)
              (Tree.witness (192 / 43) true))
            (Tree.split
              (Tree.witness (-61 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 43) true)
                    (Tree.witness (-192 / 145) false))
                  (Tree.witness (192 / 43) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 43) true)
                      (Tree.split
                        (Tree.witness (-61 / 96) true)
                        (Tree.witness (-9 / 32) true)))
                    (Tree.witness (-61 / 96) true))
                  (Tree.witness (-121 / 192) true))))))
        (Tree.witness (192 / 43) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRRLL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (21 / 32), (43 / 64), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (21 / 32), (43 / 64), (5 / 16), (11 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRRLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-96 / 73) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-41 / 64) true)
          (Tree.split
            (Tree.witness (-125 / 192) true)
            (Tree.split
              (Tree.witness (-192 / 145) false)
              (Tree.witness (-31 / 48) true))))
        (Tree.witness (-125 / 192) true))
      (Tree.witness (-125 / 192) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRRLRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (5 / 16), (21 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (5 / 16), (21 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 73) false)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 43) true)
                (Tree.witness (-96 / 73) false))
              (Tree.witness (32 / 7) true)))
          (Tree.witness (192 / 43) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 73) false)
            (Tree.split
              (Tree.witness (-192 / 145) false)
              (Tree.split
                (Tree.witness (192 / 43) true)
                (Tree.witness (-96 / 73) false))))
          (Tree.split
            (Tree.witness (192 / 43) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (192 / 43) true)))))
      (Tree.witness (-192 / 145) false))
    (Tree.split
      (Tree.witness (32 / 7) true)
      (Tree.split
        (Tree.witness (192 / 43) true)
        (Tree.witness (-192 / 145) false))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRRLRRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRRLRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 43) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 145) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 43) true)
                    (Tree.witness (-61 / 96) true))
                  (Tree.witness (-61 / 96) true)))
              (Tree.witness (192 / 43) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-61 / 96) true)
              (Tree.witness (192 / 43) true))
            (Tree.witness (-192 / 145) false)))
        (Tree.witness (192 / 43) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-41 / 64) true)
              (Tree.witness (192 / 43) true))
            (Tree.split
              (Tree.witness (-61 / 96) true)
              (Tree.witness (192 / 43) true)))
          (Tree.witness (-61 / 96) true))
        (Tree.witness (-61 / 96) true)))
    (Tree.split
      (Tree.witness (192 / 43) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-9 / 32) true)
          (Tree.split
            (Tree.witness (192 / 43) true)
            (Tree.witness (-53 / 192) true)))
        (Tree.witness (192 / 43) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRRLRRRLLL : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-41 / 128), (9 / 16), (73 / 128), (43 / 64), (87 / 128), (21 / 64), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-41 / 128), (9 / 16), (73 / 128), (43 / 64), (87 / 128), (21 / 64), (11 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRRLRRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRRLRRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 145) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 43) true)
                    (Tree.split
                      (Tree.witness (-61 / 96) true)
                      (Tree.witness (-13 / 48) true)))
                  (Tree.witness (-121 / 192) true))
                (Tree.witness (-121 / 192) true)))
            (Tree.split
              (Tree.witness (-13 / 48) true)
              (Tree.split
                (Tree.witness (-53 / 192) true)
                (Tree.witness (192 / 43) true))))
          (Tree.split
            (Tree.witness (-192 / 145) false)
            (Tree.witness (-13 / 48) true)))
        (Tree.witness (-192 / 145) false))
      (Tree.split
        (Tree.witness (192 / 43) true)
        (Tree.witness (-192 / 145) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-61 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-53 / 192) true)
                (Tree.witness (192 / 43) true))
              (Tree.split
                (Tree.witness (-53 / 192) true)
                (Tree.witness (192 / 43) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-121 / 192) true)
                    (Tree.witness (9 / 64) false))
                  (Tree.witness (-41 / 64) true))
                (Tree.witness (-41 / 64) true))
              (Tree.witness (-41 / 64) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-53 / 192) true)
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.split
                    (Tree.witness (192 / 43) true)
                    (Tree.split
                      (Tree.witness (-61 / 96) true)
                      (Tree.witness (-1638027 / 6250000) true)))))
              (Tree.split
                (Tree.witness (-53 / 192) true)
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.witness (-61 / 96) true))))))
        (Tree.split
          (Tree.split
            (Tree.witness (-31 / 48) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.witness (-61 / 96) true))
                (Tree.witness (-61 / 96) true))
              (Tree.witness (-41 / 64) true)))
          (Tree.split
            (Tree.witness (-31 / 48) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 145) false)
                (Tree.witness (-61 / 96) true))
              (Tree.witness (-61 / 96) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 43) true)
          (Tree.split
            (Tree.witness (-31 / 48) true)
            (Tree.witness (192 / 43) true)))
        (Tree.witness (-41 / 64) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRRLRRRLLRL : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-41 / 128), (9 / 16), (73 / 128), (87 / 128), (11 / 16), (21 / 64), (43 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-41 / 128), (9 / 16), (73 / 128), (87 / 128), (11 / 16), (21 / 64), (43 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRRLRRRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRRLRRRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-53 / 192) true)
      (Tree.witness (192 / 43) true))
    (Tree.split
      (Tree.witness (-53 / 192) true)
      (Tree.split
        (Tree.witness (192 / 43) true)
        (Tree.split
          (Tree.witness (192 / 43) true)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 43) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.witness (-41 / 64) true))
                (Tree.witness (-41 / 64) true)))
            (Tree.witness (-53 / 192) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRRLRRRLLRR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-41 / 128), (9 / 16), (73 / 128), (87 / 128), (11 / 16), (43 / 128), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-41 / 128), (9 / 16), (73 / 128), (87 / 128), (11 / 16), (43 / 128), (11 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRRLRRRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRRLRRRLLR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-41 / 128), (9 / 16), (73 / 128), (87 / 128), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-41 / 128), (9 / 16), (73 / 128), (87 / 128), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) 4 = (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-41 / 128), (9 / 16), (73 / 128), (87 / 128), (11 / 16), (21 / 64), (43 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-41 / 128), (9 / 16), (73 / 128), (87 / 128), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) 4 = (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-41 / 128), (9 / 16), (73 / 128), (87 / 128), (11 / 16), (43 / 128), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-41 / 128), (9 / 16), (73 / 128), (87 / 128), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRRLRRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRRLRRRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRRLRRRLL : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-41 / 128), (9 / 16), (73 / 128), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-41 / 128), (9 / 16), (73 / 128), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) 3 = (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-41 / 128), (9 / 16), (73 / 128), (43 / 64), (87 / 128), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-41 / 128), (9 / 16), (73 / 128), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) 3 = (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-41 / 128), (9 / 16), (73 / 128), (87 / 128), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-41 / 128), (9 / 16), (73 / 128), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRRLRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRRLRRRLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRRLRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-121 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 145) false)
                (Tree.witness (-55 / 192) true))
              (Tree.split
                (Tree.witness (-96 / 73) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-96 / 73) false))
          (Tree.split
            (Tree.witness (192 / 43) true)
            (Tree.witness (-96 / 73) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-61 / 96) true)
                (Tree.witness (-9 / 32) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-53 / 192) true)
                    (Tree.witness (-61 / 96) true))
                  (Tree.witness (-61 / 96) true))
                (Tree.witness (-9 / 32) true)))
            (Tree.split
              (Tree.witness (-5 / 8) true)
              (Tree.split
                (Tree.witness (-41 / 64) true)
                (Tree.witness (-53 / 192) true))))
          (Tree.split
            (Tree.witness (192 / 43) true)
            (Tree.witness (-41 / 64) true)))))
    (Tree.split
      (Tree.witness (-192 / 145) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 73) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-13 / 48) true))
            (Tree.witness (-96 / 73) false))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 43) true)
              (Tree.split
                (Tree.witness (-96 / 73) false)
                (Tree.witness (-53 / 192) true)))
            (Tree.witness (-96 / 73) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 145) false)
                  (Tree.witness (-61 / 96) true))
                (Tree.witness (-9 / 32) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 145) false)
                  (Tree.split
                    (Tree.witness (-53 / 192) true)
                    (Tree.witness (-41 / 64) true)))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-192 / 145) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-41 / 64) true)
                (Tree.witness (192 / 43) true))
              (Tree.split
                (Tree.witness (-41 / 64) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-9 / 32) true)
                    (Tree.witness (192 / 43) true))
                  (Tree.split
                    (Tree.witness (-53 / 192) true)
                    (Tree.witness (-61 / 96) true)))))
            (Tree.witness (-61 / 96) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRRLRRRLR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-41 / 128), (73 / 128), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-41 / 128), (73 / 128), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRRLRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRRLRRRL : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-41 / 128), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-41 / 128), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) 2 = (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-41 / 128), (9 / 16), (73 / 128), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-41 / 128), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) 2 = (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-41 / 128), (73 / 128), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-41 / 128), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRRLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRRLRRRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRRLRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (192 / 43) true)
    (Tree.split
      (Tree.split
        (Tree.witness (-125 / 192) true)
        (Tree.witness (192 / 43) true))
      (Tree.split
        (Tree.witness (-31 / 48) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 43) true)
              (Tree.witness (-96 / 73) false))
            (Tree.witness (32 / 7) true))
          (Tree.witness (-61 / 96) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRRLRRRR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-41 / 128), (-5 / 16), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-41 / 128), (-5 / 16), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRRLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRRLRRR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) 1 = (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-41 / 128), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) 1 = (⟨(-21 / 128), (-5 / 32), (-41 / 128), (-5 / 16), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRRLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRRLRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) 0 = (⟨(-11 / 64), (-21 / 128), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) 0 = (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRRLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (21 / 32), (43 / 64), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.witness (-64 / 49) false)
        (Tree.witness (-121 / 192) true)))
    (Tree.witness (-192 / 145) false))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 2 = (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 2 = (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 1 = (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 1 = (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 0 = (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 0 = (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-55 / 192) true)
    (Tree.split
      (Tree.witness (192 / 43) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 145) false)
          (Tree.witness (-19 / 64) true))
        (Tree.split
          (Tree.witness (-96 / 73) false)
          (Tree.witness (-7 / 24) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRRL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRRRLTree : Tree :=
  (Tree.witness (-9 / 32) true)

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRRRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRRRRLTree : Tree :=
  (Tree.split
    (Tree.witness (192 / 43) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-9 / 32) true)
          (Tree.witness (32 / 7) true))
        (Tree.split
          (Tree.witness (-9 / 32) true)
          (Tree.witness (192 / 43) true)))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRRRRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 43) true)
            (Tree.split
              (Tree.witness (-96 / 73) false)
              (Tree.witness (-19 / 64) true)))
          (Tree.witness (-96 / 73) false))
        (Tree.witness (192 / 43) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 43) true)
                (Tree.split
                  (Tree.witness (-9 / 32) true)
                  (Tree.witness (-121 / 192) true)))
              (Tree.witness (-19 / 64) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-55 / 192) true)
                  (Tree.witness (192 / 43) true))
                (Tree.split
                  (Tree.witness (-9 / 32) true)
                  (Tree.split
                    (Tree.witness (192 / 43) true)
                    (Tree.witness (-41 / 64) true))))
              (Tree.witness (-7 / 24) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-121 / 192) true)
              (Tree.witness (-7 / 24) true))
            (Tree.split
              (Tree.witness (-96 / 73) false)
              (Tree.witness (-55 / 192) true))))
        (Tree.split
          (Tree.witness (192 / 43) true)
          (Tree.split
            (Tree.witness (192 / 43) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (192 / 43) true))))))
    (Tree.witness (-7 / 24) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRRRRRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (21 / 32), (43 / 64), (11 / 32), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (21 / 32), (43 / 64), (11 / 32), (3 / 8)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 73) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-192 / 145) false))
          (Tree.witness (-64 / 49) false))
        (Tree.split
          (Tree.witness (48 / 11) true)
          (Tree.witness (-96 / 73) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 145) false)
                (Tree.split
                  (Tree.witness (-9 / 32) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 43) true)
                      (Tree.split
                        (Tree.witness (-61 / 96) true)
                        (Tree.witness (-55 / 192) true)))
                    (Tree.witness (-61 / 96) true))))
              (Tree.witness (-7 / 24) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 145) false)
                (Tree.split
                  (Tree.witness (-9 / 32) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-61 / 96) true)
                        (Tree.witness (-55 / 192) true))
                      (Tree.split
                        (Tree.witness (-192 / 145) false)
                        (Tree.witness (-55 / 192) true)))
                    (Tree.witness (-96 / 73) false))))
              (Tree.witness (-7 / 24) true)))
          (Tree.witness (-4 / 3) false))
        (Tree.split
          (Tree.split
            (Tree.witness (48 / 11) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 145) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 43) true)
                      (Tree.split
                        (Tree.witness (-41 / 64) true)
                        (Tree.witness (192 / 43) true)))
                    (Tree.witness (-41 / 64) true))
                  (Tree.witness (-41 / 64) true)))
              (Tree.witness (48 / 11) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-41 / 64) true)
              (Tree.split
                (Tree.witness (-192 / 145) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 43) true)
                    (Tree.witness (-41 / 64) true))
                  (Tree.witness (-41 / 64) true))))
            (Tree.witness (-192 / 145) false)))))
    (Tree.witness (-55 / 192) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRRRRRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (43 / 64), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (43 / 64), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRRRRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (21 / 32), (43 / 64), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (43 / 64), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRRRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) 2 = (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) 2 = (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) 1 = (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) 1 = (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) 0 = (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) 0 = (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 4 = (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 4 = (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLRR)

public theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLR_checked : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLR

end CFM.Six.PhaseCover
