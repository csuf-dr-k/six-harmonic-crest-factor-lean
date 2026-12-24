module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover1LRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 5) true)
        (Tree.split
          (Tree.split
            (Tree.witness (48) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-192) true))))
          (Tree.witness (96 / 7) true)))
      (Tree.witness (48) true))
    (Tree.split
      (Tree.split
        (Tree.witness (35 / 48) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (23 / 32) false)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (192) true))
              (Tree.split
                (Tree.witness (145 / 192) false)
                (Tree.witness (192 / 5) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (131 / 192) false)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (64) true))
              (Tree.split
                (Tree.witness (45 / 64) false)
                (Tree.split
                  (Tree.witness (127 / 192) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 7) true)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.split
                          (Tree.witness (-60607241 / 100000000) true)
                          (Tree.witness (96) true))))
                    (Tree.witness (145 / 192) false))))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (65 / 96) false)
                (Tree.witness (96 / 5) true))
              (Tree.witness (127 / 192) false))
            (Tree.split
              (Tree.split
                (Tree.witness (31 / 48) false)
                (Tree.witness (192 / 11) true))
              (Tree.witness (5 / 8) false)))))
      (Tree.witness (64 / 3) true)))

private theorem cover1LRRLLL : Exterior true true false (⟨(-1), (-1 / 2), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true true false (⟨(-1), (-1 / 2), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 cover1LRRLLLTree (by decide +kernel)

private def cover1LRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192) true)
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 7) true)
              (Tree.witness (127 / 192) false))
            (Tree.witness (-23 / 32) true)))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (64 / 3) true))
              (Tree.witness (-17 / 24) true))
            (Tree.witness (-71 / 96) true))))
      (Tree.witness (192 / 11) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (11 / 16) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (48) true))
              (Tree.witness (43 / 64) false)))
          (Tree.witness (125 / 192) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (192) true)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.split
                (Tree.witness (-59 / 96) true)
                (Tree.split
                  (Tree.witness (119 / 192) false)
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-17 / 24) true)
                (Tree.witness (96 / 7) true))
              (Tree.witness (113 / 192) false))
            (Tree.witness (-137 / 192) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (96) true)
          (Tree.split
            (Tree.witness (133 / 192) false)
            (Tree.split
              (Tree.witness (64 / 3) true)
              (Tree.witness (43 / 64) false))))
        (Tree.split
          (Tree.split
            (Tree.witness (32) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (64) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (192 / 5) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (24) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-96 / 25) false))))
          (Tree.witness (32 / 3) true)))))

private theorem cover1LRRLLR : Exterior true true false (⟨(-1 / 2), (0), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true true false (⟨(-1 / 2), (0), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 cover1LRRLLRTree (by decide +kernel)


private theorem cover1LRRLL : Exterior true true false (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(-1 / 2), (0), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover1LRRLLL) (hr.symm ▸ cover1LRRLLR)

private def cover1LRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (121 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 29) false)
                (Tree.witness (119 / 192) false))
              (Tree.witness (5 / 8) false))
            (Tree.witness (107 / 192) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (32) true)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 89) false)
                (Tree.witness (29 / 48) false))
              (Tree.witness (115 / 192) false)))
          (Tree.split
            (Tree.witness (192 / 13) true)
            (Tree.split
              (Tree.witness (24 / 11) false)
              (Tree.witness (53 / 96) false)))))
      (Tree.split
        (Tree.witness (115 / 192) false)
        (Tree.split
          (Tree.witness (121 / 192) false)
          (Tree.split
            (Tree.witness (48 / 5) true)
            (Tree.witness (35 / 64) false)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (59 / 96) false)
          (Tree.split
            (Tree.split
              (Tree.witness (7 / 12) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (19 / 32) false)
                  (Tree.split
                    (Tree.witness (37 / 64) false)
                    (Tree.witness (-73 / 96) true)))
                (Tree.witness (37 / 64) false)))
            (Tree.witness (103 / 192) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (127 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (21 / 32) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (64) true)
                      (Tree.witness (41 / 64) false))
                    (Tree.witness (192 / 83) false)))
                (Tree.witness (21 / 32) false)))
            (Tree.witness (7 / 12) false))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 17) true)
              (Tree.split
                (Tree.witness (96 / 43) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (113 / 192) false)
                    (Tree.witness (-161 / 192) true))
                  (Tree.witness (32 / 3) true))))
            (Tree.witness (103 / 192) false))))
      (Tree.witness (59 / 96) false)))

private theorem cover1LRRLR : Exterior true true false (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true true false (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 0 cover1LRRLRTree (by decide +kernel)


private theorem cover1LRRL : Exterior true true false (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover1LRRLL) (hr.symm ▸ cover1LRRLR)

private def cover1LRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-11 / 16) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (48) true)
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (96 / 7) true))
        (Tree.witness (-45 / 64) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (7 / 192) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-43 / 64) true)
                        (Tree.witness (3 / 64) true))
                      (Tree.witness (-2 / 3) true)))
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-35 / 48) true)
              (Tree.split
                (Tree.witness (-23 / 32) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-131 / 192) true)
                    (Tree.witness (65 / 96) false))
                  (Tree.witness (-49 / 64) true))))
            (Tree.witness (-139 / 192) true)))
        (Tree.witness (-71 / 96) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (64) true)
                  (Tree.witness (-65 / 96) true))
                (Tree.witness (192 / 5) true))
              (Tree.split
                (Tree.witness (1 / 24) true)
                (Tree.witness (1 / 48) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (192 / 11) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (1 / 32) true)
                    (Tree.witness (96 / 5) true))
                  (Tree.witness (-65 / 96) true))
                (Tree.split
                  (Tree.witness (192 / 5) true)
                  (Tree.witness (-1 / 48) true)))))
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 3) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 7) true)
                  (Tree.witness (-35 / 48) true))
                (Tree.witness (12) true)))
            (Tree.split
              (Tree.witness (192 / 17) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 7) true)
                  (Tree.witness (-73 / 96) true))
                (Tree.witness (12) true)))))
        (Tree.split
          (Tree.witness (-1 / 192) true)
          (Tree.witness (-73 / 96) true)))))

private theorem cover1LRRRLL : Exterior true true false (⟨(-1), (-1 / 2), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true true false (⟨(-1), (-1 / 2), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 cover1LRRRLLTree (by decide +kernel)

private def cover1LRRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-11 / 16) true)
    (Tree.split
      (Tree.witness (-45 / 64) true)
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
                      (Tree.witness (24) true)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (96 / 5) true))
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-35 / 48) true)
              (Tree.split
                (Tree.witness (-47 / 64) true)
                (Tree.split
                  (Tree.witness (96 / 7) true)
                  (Tree.witness (-37 / 48) true))))
            (Tree.witness (-49 / 64) true)))
        (Tree.witness (-143 / 192) true))))

private theorem cover1LRRRLR : Exterior true true false (⟨(-1 / 2), (0), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true true false (⟨(-1 / 2), (0), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 cover1LRRRLRTree (by decide +kernel)


private theorem cover1LRRRL : Exterior true true false (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(-1 / 2), (0), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover1LRRRLL) (hr.symm ▸ cover1LRRRLR)

private def cover1LRRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-35 / 48) true)
                  (Tree.witness (48 / 23) false))
                (Tree.witness (-145 / 192) true))
              (Tree.witness (64 / 31) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-49 / 64) true)
                  (Tree.witness (29 / 48) false))
                (Tree.witness (-51 / 64) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-25 / 32) true)
                  (Tree.witness (192 / 91) false))
                (Tree.witness (-5 / 6) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (19 / 32) false))
                (Tree.witness (-25 / 32) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-73 / 96) true)
                  (Tree.witness (32 / 15) false))
                (Tree.witness (-155 / 192) true)))
            (Tree.split
              (Tree.witness (-47 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-155 / 192) true)
                  (Tree.witness (9 / 16) false))
                (Tree.witness (-161 / 192) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 101) false)
            (Tree.split
              (Tree.split
                (Tree.witness (9 / 16) false)
                (Tree.witness (64 / 37) false))
              (Tree.witness (48 / 25) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (53 / 96) false)
                (Tree.split
                  (Tree.witness (-23 / 32) true)
                  (Tree.witness (16 / 9) false)))
              (Tree.witness (48 / 25) false))
            (Tree.split
              (Tree.witness (113 / 192) false)
              (Tree.split
                (Tree.witness (25 / 48) false)
                (Tree.split
                  (Tree.witness (-79 / 96) true)
                  (Tree.witness (25 / 48) false)))))))
      (Tree.split
        (Tree.witness (-13 / 16) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-32 / 21) false)
              (Tree.witness (192 / 103) false))
            (Tree.witness (-73 / 96) true))
          (Tree.split
            (Tree.witness (-64 / 41) false)
            (Tree.witness (-155 / 192) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (48 / 23) false)
          (Tree.split
            (Tree.witness (32 / 15) false)
            (Tree.witness (64 / 9) true)))
        (Tree.witness (64 / 33) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-161 / 192) true)
              (Tree.witness (192 / 91) false))
            (Tree.witness (-55 / 64) true))
          (Tree.witness (-5 / 6) true))
        (Tree.witness (32 / 19) false))))

private theorem cover1LRRRRLL : Exterior true true false (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true true false (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 cover1LRRRRLLTree (by decide +kernel)

private def cover1LRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (67 / 96) false)
              (Tree.split
                (Tree.witness (31 / 48) false)
                (Tree.witness (-27 / 32) true)))
            (Tree.witness (65 / 96) false))
          (Tree.split
            (Tree.split
              (Tree.witness (125 / 192) false)
              (Tree.split
                (Tree.witness (115 / 192) false)
                (Tree.witness (-41 / 48) true)))
            (Tree.witness (119 / 192) false)))
        (Tree.witness (37 / 64) false))
      (Tree.split
        (Tree.witness (-27 / 32) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-163 / 192) true)
                  (Tree.split
                    (Tree.witness (96 / 59) false)
                    (Tree.split
                      (Tree.witness (-13 / 16) true)
                      (Tree.witness (109 / 192) false))))
                (Tree.witness (-7 / 8) true))
              (Tree.witness (-7 / 8) true))
            (Tree.split
              (Tree.witness (59 / 96) false)
              (Tree.witness (-55 / 64) true)))
          (Tree.split
            (Tree.witness (-53 / 64) true)
            (Tree.witness (113 / 192) false)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 31) true)
            (Tree.split
              (Tree.split
                (Tree.witness (5 / 8) false)
                (Tree.split
                  (Tree.witness (-53 / 64) true)
                  (Tree.split
                    (Tree.witness (192 / 103) false)
                    (Tree.witness (-83 / 96) true))))
              (Tree.witness (96 / 13) true)))
          (Tree.witness (192 / 31) true))
        (Tree.split
          (Tree.witness (192 / 103) false)
          (Tree.split
            (Tree.witness (24 / 13) false)
            (Tree.witness (33 / 64) false))))
      (Tree.split
        (Tree.witness (-167 / 192) true)
        (Tree.witness (-29 / 32) true))))

private theorem cover1LRRRRLR : Exterior true true false (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true true false (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 cover1LRRRRLRTree (by decide +kernel)


private theorem cover1LRRRRL : Exterior true true false (⟨(-1), (-1 / 2), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1), (-1 / 2), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover1LRRRRLL) (hr.symm ▸ cover1LRRRRLR)

private def cover1LRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-145 / 192) true)
          (Tree.split
            (Tree.witness (37 / 64) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (33 / 64) false))
              (Tree.witness (-49 / 64) true))))
        (Tree.witness (-77 / 96) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (48 / 7) true)
                  (Tree.witness (-5 / 6) true))
                (Tree.witness (64 / 9) true))
              (Tree.witness (32 / 5) true))
            (Tree.witness (-73 / 96) true))
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 33) false)
              (Tree.split
                (Tree.witness (103 / 192) false)
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (95 / 192) false)
                (Tree.witness (96 / 49) false))
              (Tree.split
                (Tree.witness (47 / 96) false)
                (Tree.witness (24 / 13) false)))))
        (Tree.split
          (Tree.witness (-55 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-163 / 192) true)
                (Tree.witness (192 / 103) false))
              (Tree.witness (-59 / 64) true))
            (Tree.witness (-175 / 192) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-51 / 64) true)
              (Tree.witness (7 / 12) false))
            (Tree.witness (-161 / 192) true))
          (Tree.witness (17 / 32) false))
        (Tree.witness (-167 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (6) true)
            (Tree.witness (-83 / 96) true))
          (Tree.witness (25 / 48) false))
        (Tree.witness (-29 / 32) true))))

private theorem cover1LRRRRR : Exterior true true false (⟨(-1 / 2), (0), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true true false (⟨(-1 / 2), (0), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 cover1LRRRRRTree (by decide +kernel)


private theorem cover1LRRRR : Exterior true true false (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(-1 / 2), (0), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover1LRRRRL) (hr.symm ▸ cover1LRRRRR)


private theorem cover1LRRR : Exterior true true false (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover1LRRRL) (hr.symm ▸ cover1LRRRR)


private theorem cover1LRR : Exterior true true false (⟨(-1), (0), (0), (1), (0), (1), (-1), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (0), (1), (-1), (1), (-1), (1)⟩ : Box) 3 = (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (-1), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (0), (1), (-1), (1), (-1), (1)⟩ : Box) 3 = (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1), (0), (0), (1), (0), (1), (-1), (1), (-1), (1)⟩ : Box) 3 (hl.symm ▸ cover1LRRL) (hr.symm ▸ cover1LRRR)

public theorem cover1LRR_checked : Exterior true true false (⟨(-1), (0), (0), (1), (0), (1), (-1), (1), (-1), (1)⟩ : Box) := cover1LRR
private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLLLTree : Tree :=
  (Tree.witness (-60607241 / 100000000) true)

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLLRLLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-60607241 / 100000000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (24 / 5) true)
          (Tree.witness (-192 / 73) true))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (24 / 5) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (-29 / 48) true))
        (Tree.witness (-115 / 192) true))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLLRLLLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (1 / 2), (33 / 64), (7 / 32), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (1 / 2), (33 / 64), (7 / 32), (1 / 4)⟩ : Box) 4 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLLRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLLRLLLRTree : Tree :=
  (Tree.split
    (Tree.witness (-115 / 192) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (-115 / 192) true)))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 73) true)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.witness (24 / 5) true)
                    (Tree.witness (-50000000 / 18699419) true))))
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (25000000 / 5300587) true)))))
          (Tree.witness (-50000000 / 18699419) true))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-115 / 192) true))))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-29 / 48) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 73) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))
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
                  (Tree.witness (-13 / 48) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-29 / 48) true))))))
          (Tree.split
            (Tree.witness (-19 / 32) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.witness (-60607241 / 100000000) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLLRLLLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (33 / 64), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (33 / 64), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 4 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLLRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLLRLLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 3 = (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (1 / 2), (33 / 64), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 3 = (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (33 / 64), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLLRLLLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLLRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (-29 / 48) true)
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLLRLLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (33 / 64), (17 / 32), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (33 / 64), (17 / 32), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 3 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLLRLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (17 / 32), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (17 / 32), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 2 = (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (17 / 32), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 2 = (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (33 / 64), (17 / 32), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (17 / 32), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLLRLLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-19 / 32) true)
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLLRLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (17 / 32), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (17 / 32), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 2 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLLRL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 1 = (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (17 / 32), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 1 = (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (17 / 32), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLLRLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-29 / 48) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-115 / 192) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.witness (-60607241 / 100000000) true))
                        (Tree.witness (-29 / 48) true))
                      (Tree.witness (-60607241 / 100000000) true))))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLLRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 1 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLLR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 0 = (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 0 = (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLLRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (1 / 2), (17 / 32), (3 / 16), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (1 / 2), (17 / 32), (3 / 16), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (1 / 2), (17 / 32), (3 / 16), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (1 / 2), (17 / 32), (3 / 16), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLLR)

public theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLL_checked : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (1 / 2), (17 / 32), (3 / 16), (1 / 4)⟩ : Box) := cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLLTree : Tree :=
  (Tree.split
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
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-50000000 / 38852541) false))))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.witness (-50000000 / 18699419) true))
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (25000000 / 5300587) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLL : Exterior false true false (⟨(-3 / 16), (-47 / 256), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-47 / 256), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (-50000000 / 18699419) true))
    (Tree.witness (25000000 / 5300587) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLLLL : Exterior false true false (⟨(-47 / 256), (-93 / 512), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-93 / 512), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLLLRLLTree : Tree :=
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
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-50000000 / 18699419) true))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-50000000 / 18699419) true))
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-8 / 3) true))
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.witness (25000000 / 5300587) true))))))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLLLRLL : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-50000000 / 18699419) true)))
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.witness (25000000 / 5300587) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-50000000 / 18699419) true))
            (Tree.witness (-50000000 / 18699419) true)))
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-50000000 / 18699419) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-50000000 / 18699419) true)))
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-50000000 / 18699419) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLLLRLR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (261 / 512), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (261 / 512), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLLLRL : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) := by
  have hl : left (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) 2 = (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) 2 = (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (261 / 512), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLLLRRTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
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
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLLLRR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-199 / 512), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-23 / 128), (-199 / 512), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLLLR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) := by
  have hl : left (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) 1 = (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) 1 = (⟨(-93 / 512), (-23 / 128), (-199 / 512), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLLL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) 0 = (⟨(-47 / 256), (-93 / 512), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) 0 = (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLLRTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLLR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (65 / 256), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (65 / 256), (33 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (33 / 128)⟩ : Box) 4 = (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (33 / 128)⟩ : Box) 4 = (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (33 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-50000000 / 18699419) true)))))
          (Tree.witness (25000000 / 5300587) true))
        Tree.localLeaf)
      (Tree.witness (-50000000 / 18699419) true))
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true))
        Tree.localLeaf)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLL : Exterior false true false (⟨(-47 / 256), (-93 / 512), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-93 / 512), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-50000000 / 18699419) true))))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.witness (-50000000 / 18699419) true))
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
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
          (Tree.witness (25000000 / 5300587) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRLLLLL : Exterior false true false (⟨(-93 / 512), (-185 / 1024), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-185 / 1024), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRLLLLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-50000000 / 18699419) true))
          (Tree.witness (-50000000 / 18699419) true))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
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
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-8 / 3) true)))))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-50000000 / 18699419) true))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (25000000 / 5300587) true))))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRLLLLRLLL : Exterior false true false (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (145 / 256), (581 / 1024), (1 / 4), (129 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (145 / 256), (581 / 1024), (1 / 4), (129 / 512)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRLLLLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRLLLLRLLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-50000000 / 18699419) true)
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (25000000 / 5300587) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRLLLLRLLRLL : Exterior false true false (⟨(-185 / 1024), (-369 / 2048), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (581 / 1024), (291 / 512), (1 / 4), (257 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-185 / 1024), (-369 / 2048), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (581 / 1024), (291 / 512), (1 / 4), (257 / 1024)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRLLLLRLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRLLLLRLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-50000000 / 18699419) true)))
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-50000000 / 18699419) true))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-50000000 / 18699419) true))))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.witness (-50000000 / 18699419) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRLLLLRLLRLRL : Exterior false true false (⟨(-369 / 2048), (-23 / 128), (-25 / 64), (-799 / 2048), (65 / 128), (521 / 1024), (581 / 1024), (291 / 512), (1 / 4), (257 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-369 / 2048), (-23 / 128), (-25 / 64), (-799 / 2048), (65 / 128), (521 / 1024), (581 / 1024), (291 / 512), (1 / 4), (257 / 1024)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRLLLLRLLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRLLLLRLLRLRRLTree : Tree :=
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
                (Tree.witness (-60607241 / 100000000) true)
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
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (25000000 / 5300587) true)))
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
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (15679283 / 100000000) false)))))
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (25000000 / 5300587) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRLLLLRLLRLRRL : Exterior false true false (⟨(-369 / 2048), (-23 / 128), (-799 / 2048), (-399 / 1024), (65 / 128), (1041 / 2048), (581 / 1024), (291 / 512), (1 / 4), (257 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-369 / 2048), (-23 / 128), (-799 / 2048), (-399 / 1024), (65 / 128), (1041 / 2048), (581 / 1024), (291 / 512), (1 / 4), (257 / 1024)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRLLLLRLLRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRLLLLRLLRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-50000000 / 18699419) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-50000000 / 18699419) true))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-50000000 / 18699419) true))
          (Tree.witness (25000000 / 5300587) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (-50000000 / 18699419) true)))
        (Tree.split
          (Tree.witness (-8 / 3) true)
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-50000000 / 18699419) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-50000000 / 18699419) true))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-1638027 / 6250000) true))))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRLLLLRLLRLRRR : Exterior false true false (⟨(-369 / 2048), (-23 / 128), (-799 / 2048), (-399 / 1024), (1041 / 2048), (521 / 1024), (581 / 1024), (291 / 512), (1 / 4), (257 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-369 / 2048), (-23 / 128), (-799 / 2048), (-399 / 1024), (1041 / 2048), (521 / 1024), (581 / 1024), (291 / 512), (1 / 4), (257 / 1024)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRLLLLRLLRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRLLLLRLLRLRR : Exterior false true false (⟨(-369 / 2048), (-23 / 128), (-799 / 2048), (-399 / 1024), (65 / 128), (521 / 1024), (581 / 1024), (291 / 512), (1 / 4), (257 / 1024)⟩ : Box) := by
  have hl : left (⟨(-369 / 2048), (-23 / 128), (-799 / 2048), (-399 / 1024), (65 / 128), (521 / 1024), (581 / 1024), (291 / 512), (1 / 4), (257 / 1024)⟩ : Box) 2 = (⟨(-369 / 2048), (-23 / 128), (-799 / 2048), (-399 / 1024), (65 / 128), (1041 / 2048), (581 / 1024), (291 / 512), (1 / 4), (257 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-369 / 2048), (-23 / 128), (-799 / 2048), (-399 / 1024), (65 / 128), (521 / 1024), (581 / 1024), (291 / 512), (1 / 4), (257 / 1024)⟩ : Box) 2 = (⟨(-369 / 2048), (-23 / 128), (-799 / 2048), (-399 / 1024), (1041 / 2048), (521 / 1024), (581 / 1024), (291 / 512), (1 / 4), (257 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-369 / 2048), (-23 / 128), (-799 / 2048), (-399 / 1024), (65 / 128), (521 / 1024), (581 / 1024), (291 / 512), (1 / 4), (257 / 1024)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRLLLLRLLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRLLLLRLLRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRLLLLRLLRLR : Exterior false true false (⟨(-369 / 2048), (-23 / 128), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (581 / 1024), (291 / 512), (1 / 4), (257 / 1024)⟩ : Box) := by
  have hl : left (⟨(-369 / 2048), (-23 / 128), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (581 / 1024), (291 / 512), (1 / 4), (257 / 1024)⟩ : Box) 1 = (⟨(-369 / 2048), (-23 / 128), (-25 / 64), (-799 / 2048), (65 / 128), (521 / 1024), (581 / 1024), (291 / 512), (1 / 4), (257 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-369 / 2048), (-23 / 128), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (581 / 1024), (291 / 512), (1 / 4), (257 / 1024)⟩ : Box) 1 = (⟨(-369 / 2048), (-23 / 128), (-799 / 2048), (-399 / 1024), (65 / 128), (521 / 1024), (581 / 1024), (291 / 512), (1 / 4), (257 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-369 / 2048), (-23 / 128), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (581 / 1024), (291 / 512), (1 / 4), (257 / 1024)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRLLLLRLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRLLLLRLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRLLLLRLLRL : Exterior false true false (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (581 / 1024), (291 / 512), (1 / 4), (257 / 1024)⟩ : Box) := by
  have hl : left (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (581 / 1024), (291 / 512), (1 / 4), (257 / 1024)⟩ : Box) 0 = (⟨(-185 / 1024), (-369 / 2048), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (581 / 1024), (291 / 512), (1 / 4), (257 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (581 / 1024), (291 / 512), (1 / 4), (257 / 1024)⟩ : Box) 0 = (⟨(-369 / 2048), (-23 / 128), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (581 / 1024), (291 / 512), (1 / 4), (257 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (581 / 1024), (291 / 512), (1 / 4), (257 / 1024)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRLLLLRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRLLLLRLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRLLLLRLLRRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRLLLLRLLRR : Exterior false true false (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (581 / 1024), (291 / 512), (257 / 1024), (129 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (581 / 1024), (291 / 512), (257 / 1024), (129 / 512)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRLLLLRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRLLLLRLLR : Exterior false true false (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (581 / 1024), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) := by
  have hl : left (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (581 / 1024), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) 4 = (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (581 / 1024), (291 / 512), (1 / 4), (257 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (581 / 1024), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) 4 = (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (581 / 1024), (291 / 512), (257 / 1024), (129 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (581 / 1024), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRLLLLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRLLLLRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRLLLLRLL : Exterior false true false (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) := by
  have hl : left (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) 3 = (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (145 / 256), (581 / 1024), (1 / 4), (129 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) 3 = (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (581 / 1024), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRLLLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRLLLLRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRLLLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-50000000 / 18699419) true))))
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-50000000 / 18699419) true)))))
    (Tree.split
      (Tree.witness (-50000000 / 18699419) true)
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-50000000 / 18699419) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRLLLLRLR : Exterior false true false (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-399 / 1024), (521 / 1024), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-399 / 1024), (521 / 1024), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRLLLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRLLLLRL : Exterior false true false (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-399 / 1024), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) := by
  have hl : left (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-399 / 1024), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) 2 = (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-399 / 1024), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) 2 = (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-399 / 1024), (521 / 1024), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-399 / 1024), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRLLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRLLLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRLLLLRRLTree : Tree :=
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
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRLLLLRRL : Exterior false true false (⟨(-185 / 1024), (-23 / 128), (-399 / 1024), (-199 / 512), (65 / 128), (521 / 1024), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-185 / 1024), (-23 / 128), (-399 / 1024), (-199 / 512), (65 / 128), (521 / 1024), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRLLLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRLLLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-50000000 / 18699419) true))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.witness (25000000 / 5300587) true)))))
            (Tree.witness (-50000000 / 18699419) true))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-50000000 / 18699419) true))
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-50000000 / 18699419) true))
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
                        (Tree.split
                          (Tree.witness (-50000000 / 18699419) true)
                          (Tree.witness (25000000 / 5300587) true))))
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.witness (25000000 / 5300587) true))))))
          (Tree.witness (25000000 / 5300587) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRLLLLRRR : Exterior false true false (⟨(-185 / 1024), (-23 / 128), (-399 / 1024), (-199 / 512), (521 / 1024), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-185 / 1024), (-23 / 128), (-399 / 1024), (-199 / 512), (521 / 1024), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRLLLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRLLLLRR : Exterior false true false (⟨(-185 / 1024), (-23 / 128), (-399 / 1024), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) := by
  have hl : left (⟨(-185 / 1024), (-23 / 128), (-399 / 1024), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) 2 = (⟨(-185 / 1024), (-23 / 128), (-399 / 1024), (-199 / 512), (65 / 128), (521 / 1024), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-185 / 1024), (-23 / 128), (-399 / 1024), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) 2 = (⟨(-185 / 1024), (-23 / 128), (-399 / 1024), (-199 / 512), (521 / 1024), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-185 / 1024), (-23 / 128), (-399 / 1024), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRLLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRLLLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRLLLLR : Exterior false true false (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) := by
  have hl : left (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) 1 = (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-399 / 1024), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) 1 = (⟨(-185 / 1024), (-23 / 128), (-399 / 1024), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRLLLL : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) := by
  have hl : left (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) 0 = (⟨(-93 / 512), (-185 / 1024), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) 0 = (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRLLLRTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRLLLR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (129 / 512), (65 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (129 / 512), (65 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRLLL : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (65 / 256)⟩ : Box) := by
  have hl : left (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (65 / 256)⟩ : Box) 4 = (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (65 / 256)⟩ : Box) 4 = (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (129 / 512), (65 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (65 / 256)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRLLRTree : Tree :=
  Tree.localLeaf

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRLLR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (291 / 512), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (291 / 512), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRLL : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) := by
  have hl : left (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) 3 = (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) 3 = (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (291 / 512), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (-29 / 48) true)))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.split
                          (Tree.witness (-50000000 / 18699419) true)
                          (Tree.witness (25000000 / 5300587) true)))
                      (Tree.witness (-50000000 / 18699419) true)))
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.witness (-60607241 / 100000000) true)))))
            (Tree.witness (-50000000 / 18699419) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-50000000 / 18699419) true))
            (Tree.witness (-50000000 / 18699419) true)))
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.witness (-50000000 / 18699419) true)))))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-50000000 / 18699419) true)))))
    Tree.localLeaf)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRLR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (261 / 512), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (261 / 512), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRL : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) := by
  have hl : left (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) 2 = (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) 2 = (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (261 / 512), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      Tree.localLeaf)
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
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (25000000 / 5300587) true))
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
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) true)
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.witness (25000000 / 5300587) true))))
      Tree.localLeaf))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-199 / 512), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-23 / 128), (-199 / 512), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) := by
  have hl : left (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) 1 = (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) 1 = (⟨(-93 / 512), (-23 / 128), (-199 / 512), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) 0 = (⟨(-47 / 256), (-93 / 512), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) 0 = (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRRTree : Tree :=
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
            Tree.localLeaf
            (Tree.witness (25000000 / 5300587) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (65 / 256), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (65 / 256), (33 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 4 = (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 4 = (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 3 = (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 3 = (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.witness (-50000000 / 18699419) true)))
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-50000000 / 38852541) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-50000000 / 18699419) true)))
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (25000000 / 5300587) true)))))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLRL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (9 / 16), (145 / 256), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (9 / 16), (145 / 256), (1 / 4), (33 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLRRTree : Tree :=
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
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-50000000 / 18699419) true)))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.split
                          (Tree.witness (25000000 / 5300587) true)
                          (Tree.witness (-60607241 / 100000000) true)))
                      (Tree.split
                        (Tree.witness (-50000000 / 18699419) true)
                        (Tree.split
                          (Tree.witness (-50000000 / 18699419) true)
                          (Tree.witness (-60607241 / 100000000) true))))
                    (Tree.witness (-50000000 / 18699419) true))
                  (Tree.witness (-60607241 / 100000000) true))))
            Tree.localLeaf)
          (Tree.witness (-50000000 / 18699419) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              Tree.localLeaf
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (-50000000 / 18699419) true)))
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.split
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
                          (Tree.witness (25000000 / 5300587) true)
                          (Tree.split
                            (Tree.witness (-50000000 / 18699419) true)
                            (Tree.witness (25000000 / 5300587) true)))
                        (Tree.witness (25000000 / 5300587) true)))
                    (Tree.witness (-50000000 / 18699419) true))
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              Tree.localLeaf
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-50000000 / 18699419) true)))))
            (Tree.witness (-50000000 / 18699419) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLRR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (145 / 256), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (145 / 256), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 3 = (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (9 / 16), (145 / 256), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 3 = (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (145 / 256), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 2 = (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 2 = (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRRTree : Tree :=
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
                Tree.localLeaf))
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.witness (25000000 / 5300587) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                Tree.localLeaf)
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (-60607241 / 100000000) true)))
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
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (25000000 / 5300587) true))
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
                            (Tree.witness (-50000000 / 18699419) true)
                            (Tree.witness (25000000 / 5300587) true))))
                      (Tree.witness (25000000 / 5300587) true))))))
            (Tree.witness (25000000 / 5300587) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 1 = (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 1 = (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 0 = (⟨(-3 / 16), (-47 / 256), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 0 = (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (33 / 128), (17 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (17 / 64)⟩ : Box) 4 = (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (17 / 64)⟩ : Box) 4 = (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (17 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRLR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRL_checked : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (17 / 64)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRL
private def cover5LRRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (8 / 5) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-55 / 96) true)
                (Tree.split
                  (Tree.witness (24 / 19) false)
                  (Tree.witness (-107 / 192) true)))
              (Tree.witness (96 / 61) false)))
          (Tree.witness (64 / 47) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 11) true)
              (Tree.witness (96 / 61) false))
            (Tree.witness (-19 / 32) true))
          (Tree.split
            (Tree.witness (96 / 11) true)
            (Tree.witness (32 / 27) false))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (12) true)
            (Tree.split
              (Tree.witness (12) true)
              (Tree.witness (8 / 5) false)))
          (Tree.witness (96 / 11) true))
        (Tree.split
          (Tree.split
            (Tree.witness (12) true)
            (Tree.split
              (Tree.witness (12) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 67) false)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (64 / 7) true))))
          (Tree.witness (48 / 5) true))))
    (Tree.split
      (Tree.witness (96 / 65) false)
      (Tree.witness (192 / 137) false)))

private theorem cover5LRRRLLLL : Exterior false true false (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 cover5LRRRLLLLTree (by decide +kernel)

private def cover5LRRRLLLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (1) false)
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LRRRLLLRLL : Exterior false true false (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 0 cover5LRRRLLLRLLTree (by decide +kernel)

private def cover5LRRRLLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-37 / 64) true)
              (Tree.witness (64 / 7) true))
            (Tree.witness (-113 / 192) true))
          (Tree.witness (64 / 7) true))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (192 / 121) false)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 25) true)
                (Tree.split
                  (Tree.witness (8) true)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (96 / 13) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 19) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (192 / 23) true)))
                (Tree.witness (-19 / 32) true))
              (Tree.witness (192 / 23) true))
            (Tree.split
              (Tree.witness (-37 / 64) true)
              (Tree.witness (96 / 11) true))))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (8) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (-60607241 / 100000000) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (48 / 5) true)
        (Tree.witness (64 / 49) false))
      (Tree.split
        (Tree.split
          (Tree.witness (41 / 48) false)
          (Tree.witness (96 / 11) true))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 49) false)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (163 / 192) false))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (161 / 192) false)))))))

private theorem cover5LRRRLLLRLRL : Exterior false true false (⟨(-1), (-3 / 4), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1), (-3 / 4), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 cover5LRRRLLLRLRLTree (by decide +kernel)

private def cover5LRRRLLLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (48 / 5) true))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (8) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (8) true))
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 19) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (64 / 7) true))
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5LRRRLLLRLRR : Exterior false true false (⟨(-3 / 4), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 4), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 cover5LRRRLLLRLRRTree (by decide +kernel)


private theorem cover5LRRRLLLRLR : Exterior false true false (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 = (⟨(-1), (-3 / 4), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 = (⟨(-3 / 4), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 (hl.symm ▸ cover5LRRRLLLRLRL) (hr.symm ▸ cover5LRRRLLLRLRR)


private theorem cover5LRRRLLLRL : Exterior false true false (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover5LRRRLLLRLL) (hr.symm ▸ cover5LRRRLLLRLR)

private def cover5LRRRLLLRRTree : Tree :=
  (Tree.split
    (Tree.witness (23 / 24) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (16 / 11) false)
          (Tree.split
            (Tree.witness (-127 / 192) true)
            (Tree.witness (31 / 32) false)))
        (Tree.witness (187 / 192) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (64 / 45) false)
                (Tree.witness (-65 / 96) true)))
            (Tree.witness (192 / 143) false))
          (Tree.witness (-67 / 96) true))
        (Tree.witness (192 / 169) false))))

private theorem cover5LRRRLLLRR : Exterior false true false (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1), (-1), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1), (-1), (0)⟩ : Box) 4 cover5LRRRLLLRRTree (by decide +kernel)


private theorem cover5LRRRLLLR : Exterior false true false (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover5LRRRLLLRL) (hr.symm ▸ cover5LRRRLLLRR)


private theorem cover5LRRRLLL : Exterior false true false (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover5LRRRLLLL) (hr.symm ▸ cover5LRRRLLLR)

private def cover5LRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (1) false)
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 5) true)
              (Tree.witness (15 / 16) false))
            (Tree.witness (1) false)))
        (Tree.witness (192 / 31) true))
      (Tree.split
        (Tree.witness (23 / 24) false)
        (Tree.split
          (Tree.witness (24 / 17) false)
          (Tree.split
            (Tree.witness (48 / 35) false)
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (24 / 17) false))
              (Tree.witness (181 / 192) false))))))
    (Tree.split
      (Tree.split
        (Tree.witness (57 / 64) false)
        (Tree.split
          (Tree.witness (91 / 96) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (57 / 64) false)
                (Tree.witness (29 / 32) false))
              (Tree.witness (157 / 192) false))
            (Tree.witness (157 / 192) false))))
      (Tree.witness (169 / 192) false)))

private theorem cover5LRRRLLR : Exterior false true false (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 cover5LRRRLLRTree (by decide +kernel)


private theorem cover5LRRRLL : Exterior false true false (⟨(-1), (-1 / 2), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (-1 / 2), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover5LRRRLLL) (hr.symm ▸ cover5LRRRLLR)

private def cover5LRRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 17) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 3) true)
              (Tree.split
                (Tree.witness (32 / 3) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.witness (192 / 23) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 3) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (192 / 23) true)
                (Tree.witness (-60607241 / 100000000) true))))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-119 / 192) true)
            (Tree.witness (48 / 35) false))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-65 / 96) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (-131 / 192) true)
                  (Tree.witness (32 / 5) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (192 / 31) true)
                    (Tree.witness (-17 / 24) true)))
                (Tree.split
                  (Tree.witness (-67 / 96) true)
                  (Tree.split
                    (Tree.witness (64 / 45) false)
                    (Tree.witness (-47 / 64) true)))))
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (32 / 23) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-133 / 192) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (192 / 143) false))))
          (Tree.witness (-137 / 192) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 23) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.witness (-65 / 96) true)))

private theorem cover5LRRRLRL : Exterior false true false (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 cover5LRRRLRLTree (by decide +kernel)

private def cover5LRRRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 11) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-37 / 64) true)
                (Tree.witness (8) true))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 13) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (181 / 192) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 47) false)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 49) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-32 / 7) false))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-192 / 43) false)))
            (Tree.split
              (Tree.witness (-192 / 43) false)
              (Tree.witness (-60607241 / 100000000) true)))))
      (Tree.witness (96 / 19) true))
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 149) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (24 / 19) false))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (16 / 13) false)
                (Tree.split
                  (Tree.witness (8 / 7) false)
                  (Tree.witness (-11 / 16) true)))
              (Tree.witness (64 / 53) false))
            (Tree.witness (47 / 48) false))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (64 / 49) false)))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (23 / 24) false))))
        (Tree.split
          (Tree.witness (-45 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-143 / 192) true))
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-133 / 192) true)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (-17 / 24) true)))))))

private theorem cover5LRRRLRRL : Exterior false true false (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 cover5LRRRLRRLTree (by decide +kernel)

private def cover5LRRRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (59 / 64) false)
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 13) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.split
              (Tree.witness (79 / 96) false)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (53 / 64) false)
              (Tree.split
                (Tree.witness (161 / 192) false)
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (77 / 96) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 35) false)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-192 / 31) false))
              (Tree.witness (-60607241 / 100000000) true))))))
    (Tree.split
      (Tree.witness (181 / 192) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (-17 / 24) true))
            (Tree.witness (-23 / 32) true))
          (Tree.witness (41 / 48) false))
        (Tree.witness (-23 / 32) true))))

private theorem cover5LRRRLRRR : Exterior false true false (⟨(-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) 3 cover5LRRRLRRRTree (by decide +kernel)


private theorem cover5LRRRLRR : Exterior false true false (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover5LRRRLRRL) (hr.symm ▸ cover5LRRRLRRR)


private theorem cover5LRRRLR : Exterior false true false (⟨(-1 / 2), (0), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (0), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover5LRRRLRL) (hr.symm ▸ cover5LRRRLRR)


private theorem cover5LRRRL : Exterior false true false (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(-1 / 2), (0), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover5LRRRLL) (hr.symm ▸ cover5LRRRLR)

private def cover5LRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.witness (48 / 31) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (6) true)
                (Tree.split
                  (Tree.witness (6) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (64 / 37) false)
                      (Tree.split
                        (Tree.witness (192 / 115) false)
                        (Tree.witness (32 / 5) true)))
                    (Tree.witness (24 / 13) false))))
              (Tree.witness (192 / 31) true))
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (32 / 5) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (32 / 5) true)
                          (Tree.split
                            (Tree.witness (192 / 29) true)
                            (Tree.witness (-50000000 / 38852541) false)))
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.witness (96 / 17) true))
                    (Tree.witness (25000000 / 5300587) true))))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (32 / 19) false))
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 131) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (96 / 59) false)
                      (Tree.witness (192 / 35) true))
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (16 / 11) false))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-50000000 / 38852541) false)
                        (Tree.split
                          (Tree.witness (192 / 35) true)
                          (Tree.witness (-43 / 64) true)))
                      (Tree.split
                        (Tree.witness (-50000000 / 38852541) false)
                        (Tree.witness (-43 / 64) true)))
                    (Tree.witness (96 / 59) false))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (48 / 35) false)
                      (Tree.split
                        (Tree.witness (-50000000 / 38852541) false)
                        (Tree.witness (-17 / 24) true)))
                    (Tree.witness (64 / 41) false))))
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (64 / 47) false)))))
          (Tree.witness (96 / 59) false))))
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.split
            (Tree.witness (48 / 41) false)
            (Tree.witness (25000000 / 5300587) true))
          (Tree.witness (25000000 / 5300587) true)))))

private theorem cover5LRRRRL : Exterior false true false (⟨(-1), (-1 / 2), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(-1), (-1 / 2), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 cover5LRRRRLTree (by decide +kernel)

private def cover5LRRRRRLLTree : Tree :=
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
                (Tree.witness (-47 / 64) true)
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LRRRRRLL : Exterior false true false (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) 3 cover5LRRRRRLLTree (by decide +kernel)

private def cover5LRRRRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (192 / 31) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 37) true)
          (Tree.witness (-7 / 12) true))
        (Tree.witness (25000000 / 5300587) true)))
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (-35 / 64) true)
            (Tree.witness (32 / 7) true)))
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LRRRRRLRL : Exterior false true false (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1)⟩ : Box) 4 cover5LRRRRRLRLTree (by decide +kernel)

private def cover5LRRRRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 23) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.split
                        (Tree.witness (-47 / 64) true)
                        (Tree.witness (192 / 137) false))))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (-17 / 24) true))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-67 / 96) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-139 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (64 / 43) false)
                    (Tree.witness (-4 / 3) false))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (48 / 11) true)
                    (Tree.witness (-137 / 192) true))
                  (Tree.witness (25000000 / 5300587) true))))))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-49 / 64) true)
              (Tree.witness (25000000 / 5300587) true)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-73 / 96) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-143 / 192) true))))
          (Tree.witness (-45 / 64) true))
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-77 / 96) true)
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (-143 / 192) true))))
    (Tree.split
      (Tree.witness (64 / 15) true)
      (Tree.split
        (Tree.split
          (Tree.witness (48 / 11) true)
          (Tree.split
            (Tree.witness (64 / 15) true)
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 15) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (64 / 15) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-3 / 4) true)))
              (Tree.witness (4) true))))
        (Tree.witness (32 / 7) true))))

private theorem cover5LRRRRRLRR : Exterior false true false (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1)⟩ : Box) 4 cover5LRRRRRLRRTree (by decide +kernel)


private theorem cover5LRRRRRLR : Exterior false true false (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover5LRRRRRLRL) (hr.symm ▸ cover5LRRRRRLRR)


private theorem cover5LRRRRRL : Exterior false true false (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover5LRRRRRLL) (hr.symm ▸ cover5LRRRRRLR)

private def cover5LRRRRRRTree : Tree :=
  (Tree.witness (64 / 15) true)

private theorem cover5LRRRRRR : Exterior false true false (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 cover5LRRRRRRTree (by decide +kernel)


private theorem cover5LRRRRR : Exterior false true false (⟨(-1 / 2), (0), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (0), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover5LRRRRRL) (hr.symm ▸ cover5LRRRRRR)


private theorem cover5LRRRR : Exterior false true false (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(-1 / 2), (0), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover5LRRRRL) (hr.symm ▸ cover5LRRRRR)


private theorem cover5LRRR : Exterior false true false (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover5LRRRL) (hr.symm ▸ cover5LRRRR)

public theorem cover5LRRR_checked : Exterior false true false (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) := cover5LRRR

end CFM.Six.PhaseCover
