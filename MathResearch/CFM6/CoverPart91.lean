module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover3LRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-37 / 48) true)
        (Tree.split
          (Tree.split
            (Tree.witness (95 / 96) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-11 / 16) true)
                (Tree.split
                  (Tree.witness (-37 / 48) true)
                  (Tree.witness (11 / 12) false)))
              (Tree.witness (29 / 32) false)))
          (Tree.witness (-73 / 96) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-143 / 192) true)
                (Tree.witness (-3 / 64) true))
              (Tree.witness (-1 / 32) true))
            (Tree.witness (-35 / 48) true))
          (Tree.witness (-77 / 96) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-24) true)
              (Tree.witness (15 / 16) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-16) true)
                    (Tree.witness (-19 / 24) true))
                  (Tree.witness (-96 / 7) true))
                (Tree.witness (-48) true))
              (Tree.witness (23 / 24) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-53 / 64) true)
                  (Tree.split
                    (Tree.witness (-96 / 5) true)
                    (Tree.witness (-55 / 64) true)))
                (Tree.split
                  (Tree.witness (-19 / 24) true)
                  (Tree.split
                    (Tree.witness (-24) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-161 / 192) true)
                          (Tree.witness (-23 / 192) true))
                        (Tree.witness (-169 / 192) true))
                      (Tree.witness (-53 / 64) true)))))
              (Tree.split
                (Tree.witness (-27 / 32) true)
                (Tree.split
                  (Tree.witness (-83 / 96) true)
                  (Tree.split
                    (Tree.witness (169 / 192) false)
                    (Tree.witness (-11 / 12) true)))))
            (Tree.split
              (Tree.split
                (Tree.witness (-149 / 192) true)
                (Tree.split
                  (Tree.witness (-53 / 64) true)
                  (Tree.split
                    (Tree.witness (-48) true)
                    (Tree.witness (-41 / 48) true))))
              (Tree.witness (-161 / 192) true))))))
    (Tree.split
      (Tree.split
        (Tree.witness (-37 / 48) true)
        (Tree.witness (55 / 64) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-7 / 192) true)
          (Tree.witness (-161 / 192) true))
        (Tree.split
          (Tree.witness (175 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-41 / 48) true)
              (Tree.witness (167 / 192) false))
            (Tree.witness (-43 / 48) true))))))

private theorem cover3LRRLLL : Exterior true false false (⟨(-1), (-1 / 2), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true false false (⟨(-1), (-1 / 2), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 cover3LRRLLLTree (by decide +kernel)

private def cover3LRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-71 / 96) true)
      (Tree.split
        (Tree.witness (-151 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-19 / 24) true)
                  (Tree.split
                    (Tree.witness (-192 / 13) true)
                    (Tree.witness (-73 / 96) true)))
                (Tree.split
                  (Tree.witness (-35 / 48) true)
                  (Tree.witness (-192 / 5) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-163 / 192) true)
                  (Tree.witness (89 / 96) false))
                (Tree.split
                  (Tree.witness (-79 / 96) true)
                  (Tree.witness (181 / 192) false))))
            (Tree.split
              (Tree.split
                (Tree.witness (-77 / 96) true)
                (Tree.split
                  (Tree.witness (-5 / 6) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 5) true)
                      (Tree.witness (-79 / 96) true))
                    (Tree.witness (-53 / 64) true))))
              (Tree.witness (-41 / 48) true)))
          (Tree.witness (-13 / 16) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (-13 / 16) true)
        (Tree.split
          (Tree.split
            (Tree.witness (85 / 96) false)
            (Tree.witness (-53 / 64) true))
          (Tree.witness (-55 / 64) true)))
      (Tree.split
        (Tree.witness (-77 / 96) true)
        (Tree.split
          (Tree.split
            (Tree.witness (181 / 192) false)
            (Tree.witness (-11 / 12) true))
          (Tree.witness (-89 / 96) true)))))

private theorem cover3LRRLLR : Exterior true false false (⟨(-1 / 2), (0), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (0), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 cover3LRRLLRTree (by decide +kernel)


private theorem cover3LRRLL : Exterior true false false (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(-1 / 2), (0), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover3LRRLLL) (hr.symm ▸ cover3LRRLLR)

private def cover3LRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-13 / 16) true)
          (Tree.split
            (Tree.witness (-55 / 64) true)
            (Tree.witness (-96 / 59) false)))
        (Tree.witness (-169 / 192) true))
      (Tree.witness (-57 / 64) true))
    (Tree.witness (-7 / 8) true))

private theorem cover3LRRLR : Exterior true false false (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 0 cover3LRRLRTree (by decide +kernel)


private theorem cover3LRRL : Exterior true false false (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover3LRRLL) (hr.symm ▸ cover3LRRLR)

private def cover3LRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (83 / 96) false)
        (Tree.split
          (Tree.witness (-192 / 11) true)
          (Tree.witness (143 / 192) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 13) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 3) true)
              (Tree.witness (53 / 64) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (55 / 64) false)
                    (Tree.split
                      (Tree.witness (-192 / 5) true)
                      (Tree.split
                        (Tree.witness (-32) true)
                        (Tree.witness (-83 / 96) true))))
                  (Tree.witness (77 / 96) false))
                (Tree.witness (-48) true))
              (Tree.witness (79 / 96) false))))
        (Tree.witness (-192 / 7) true)))
    (Tree.witness (53 / 64) false))

private theorem cover3LRRRLL : Exterior true false false (⟨(-1), (-1 / 2), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true false false (⟨(-1), (-1 / 2), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 cover3LRRRLLTree (by decide +kernel)

private def cover3LRRRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (175 / 192) false)
        (Tree.split
          (Tree.witness (-41 / 64) true)
          (Tree.witness (173 / 192) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (149 / 192) false)
            (Tree.split
              (Tree.witness (-37 / 48) true)
              (Tree.witness (149 / 192) false)))
          (Tree.witness (149 / 192) false))
        (Tree.witness (-49 / 64) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-32) true)
        (Tree.split
          (Tree.witness (-61 / 96) true)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (-192 / 5) true))))
      (Tree.split
        (Tree.witness (71 / 96) false)
        (Tree.witness (-23 / 32) true))))

private theorem cover3LRRRLRLL : Exterior true false false (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 cover3LRRRLRLLTree (by decide +kernel)

private def cover3LRRRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 7) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-16) true)
                (Tree.witness (-35 / 48) true))
              (Tree.witness (-16) true))
            (Tree.witness (-192 / 5) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (29 / 32) false)
                  (Tree.witness (-161 / 192) true))
                (Tree.witness (-27 / 32) true))
              (Tree.witness (-192 / 5) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15 / 16) false)
                  (Tree.witness (-192 / 83) false))
                (Tree.split
                  (Tree.witness (175 / 192) false)
                  (Tree.witness (-85 / 96) true)))
              (Tree.witness (-32) true)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 5) true)
                (Tree.witness (-163 / 192) true))
              (Tree.witness (-64) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-32) true)
                (Tree.split
                  (Tree.witness (48) true)
                  (Tree.witness (-83 / 96) true)))
              (Tree.witness (-192 / 5) true)))
          (Tree.split
            (Tree.witness (157 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (163 / 192) false)
                (Tree.witness (-11 / 12) true))
              (Tree.witness (77 / 96) false))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-27 / 32) true)
              (Tree.split
                (Tree.witness (-64) true)
                (Tree.witness (-161 / 192) true)))
            (Tree.split
              (Tree.witness (-19 / 24) true)
              (Tree.split
                (Tree.witness (-192 / 5) true)
                (Tree.split
                  (Tree.witness (192) true)
                  (Tree.witness (-167 / 192) true)))))
          (Tree.split
            (Tree.witness (-79 / 96) true)
            (Tree.split
              (Tree.witness (-29 / 32) true)
              (Tree.split
                (Tree.witness (96) true)
                (Tree.witness (-175 / 192) true)))))))
    (Tree.split
      (Tree.witness (-24) true)
      (Tree.split
        (Tree.witness (-96) true)
        (Tree.split
          (Tree.witness (64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (151 / 192) false)
              (Tree.witness (48) true))
            (Tree.witness (192 / 5) true))))))

private theorem cover3LRRRLRLR : Exterior true false false (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) 3 cover3LRRRLRLRTree (by decide +kernel)


private theorem cover3LRRRLRL : Exterior true false false (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover3LRRRLRLL) (hr.symm ▸ cover3LRRRLRLR)

private def cover3LRRRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (53 / 64) false)
    (Tree.split
      (Tree.split
        (Tree.witness (29 / 32) false)
        (Tree.split
          (Tree.witness (19 / 24) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-7 / 8) true)
              (Tree.split
                (Tree.witness (-31 / 32) true)
                (Tree.witness (19 / 24) false)))
            (Tree.witness (51 / 64) false))))
      (Tree.split
        (Tree.split
          (Tree.witness (155 / 192) false)
          (Tree.split
            (Tree.witness (-64) true)
            (Tree.split
              (Tree.witness (145 / 192) false)
              (Tree.witness (-192 / 71) false))))
        (Tree.witness (145 / 192) false))))

private theorem cover3LRRRLRR : Exterior true false false (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 cover3LRRRLRRTree (by decide +kernel)


private theorem cover3LRRRLR : Exterior true false false (⟨(-1 / 2), (0), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (0), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover3LRRRLRL) (hr.symm ▸ cover3LRRRLRR)


private theorem cover3LRRRL : Exterior true false false (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(-1 / 2), (0), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover3LRRRLL) (hr.symm ▸ cover3LRRRLR)

private def cover3LRRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (139 / 192) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 121) false)
                    (Tree.witness (17 / 24) false))
                  (Tree.witness (71 / 96) false)))
              (Tree.witness (131 / 192) false))
            (Tree.split
              (Tree.witness (-5 / 6) true)
              (Tree.witness (23 / 32) false)))
          (Tree.split
            (Tree.witness (133 / 192) false)
            (Tree.split
              (Tree.witness (-175 / 192) true)
              (Tree.witness (131 / 192) false))))
        (Tree.split
          (Tree.split
            (Tree.witness (17 / 24) false)
            (Tree.split
              (Tree.witness (-83 / 96) true)
              (Tree.witness (67 / 96) false)))
          (Tree.witness (17 / 24) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-8 / 5) false)
              (Tree.split
                (Tree.witness (2 / 3) false)
                (Tree.witness (-96 / 17) true)))
            (Tree.split
              (Tree.witness (-64 / 39) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 7) true)
                  (Tree.witness (-96 / 53) false))
                (Tree.witness (-192 / 109) false))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-179 / 192) true)
                (Tree.witness (-192 / 113) false))
              (Tree.witness (31 / 48) false))
            (Tree.witness (-61 / 64) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 61) false)
              (Tree.witness (2 / 3) false))
            (Tree.witness (-64 / 37) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-91 / 96) true)
              (Tree.witness (119 / 192) false))
            (Tree.witness (-31 / 32) true)))))
    (Tree.split
      (Tree.witness (43 / 64) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (59 / 96) false)
            (Tree.split
              (Tree.split
                (Tree.witness (121 / 192) false)
                (Tree.split
                  (Tree.witness (-192 / 23) true)
                  (Tree.witness (5 / 8) false)))
              (Tree.witness (115 / 192) false)))
          (Tree.witness (59 / 96) false))
        (Tree.witness (39 / 64) false))))

private theorem cover3LRRRRLLL : Exterior true false false (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) 3 cover3LRRRRLLLTree (by decide +kernel)

private def cover3LRRRRLLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-83 / 96) true)
                (Tree.split
                  (Tree.witness (-175 / 192) true)
                  (Tree.witness (-32 / 3) true)))
              (Tree.witness (-11 / 12) true))
            (Tree.witness (-167 / 192) true))
          (Tree.witness (-181 / 192) true))
        (Tree.split
          (Tree.witness (-16) true)
          (Tree.split
            (Tree.witness (-16) true)
            (Tree.split
              (Tree.witness (-192 / 17) true)
              (Tree.witness (-175 / 192) true)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-29 / 32) true)
                  (Tree.witness (-64 / 5) true))
                (Tree.split
                  (Tree.witness (-43 / 48) true)
                  (Tree.witness (-16) true)))
              (Tree.witness (-175 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-11 / 12) true)
                  (Tree.witness (-16) true))
                (Tree.split
                  (Tree.witness (-29 / 32) true)
                  (Tree.witness (-64 / 3) true)))
              (Tree.witness (-59 / 64) true)))
          (Tree.witness (-23 / 24) true))
        (Tree.split
          (Tree.witness (-64 / 3) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 5) true)
              (Tree.split
                (Tree.witness (-64 / 3) true)
                (Tree.split
                  (Tree.witness (-47 / 48) true)
                  (Tree.witness (-192 / 11) true))))
            (Tree.split
              (Tree.witness (-16) true)
              (Tree.split
                (Tree.witness (-89 / 96) true)
                (Tree.split
                  (Tree.witness (-63 / 64) true)
                  (Tree.witness (-64 / 3) true))))))))
    (Tree.split
      (Tree.split
        (Tree.witness (-91 / 96) true)
        (Tree.witness (137 / 192) false))
      (Tree.split
        (Tree.witness (-185 / 192) true)
        (Tree.split
          (Tree.witness (3 / 4) false)
          (Tree.witness (-95 / 96) true)))))

private theorem cover3LRRRRLLRLLL : Exterior true false false (⟨(-1), (-3 / 4), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(-1), (-3 / 4), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 cover3LRRRRLLRLLLTree (by decide +kernel)

private def cover3LRRRRLLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-57 / 64) true)
        (Tree.split
          (Tree.witness (3 / 4) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-16) true)
              (Tree.witness (-89 / 96) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-169 / 192) true)
                (Tree.split
                  (Tree.witness (-91 / 96) true)
                  (Tree.witness (65 / 96) false)))
              (Tree.witness (-91 / 96) true)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-169 / 192) true)
                (Tree.split
                  (Tree.witness (-11 / 12) true)
                  (Tree.witness (-192 / 5) true)))
              (Tree.witness (-179 / 192) true))
            (Tree.witness (-43 / 48) true))
          (Tree.witness (-31 / 32) true))
        (Tree.split
          (Tree.witness (-48) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 3) true)
                (Tree.split
                  (Tree.witness (-11 / 12) true)
                  (Tree.witness (-192 / 11) true)))
              (Tree.witness (-181 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-61 / 64) true)
                  (Tree.witness (-192 / 7) true))
                (Tree.split
                  (Tree.witness (-91 / 96) true)
                  (Tree.witness (-32) true)))
              (Tree.witness (-31 / 32) true))))))
    (Tree.split
      (Tree.witness (-57 / 64) true)
      (Tree.split
        (Tree.witness (-31 / 32) true)
        (Tree.split
          (Tree.witness (35 / 48) false)
          (Tree.witness (-191 / 192) true)))))

private theorem cover3LRRRRLLRLLR : Exterior true false false (⟨(-3 / 4), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(-3 / 4), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 cover3LRRRRLLRLLRTree (by decide +kernel)


private theorem cover3LRRRRLLRLL : Exterior true false false (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(-1), (-3 / 4), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(-3 / 4), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover3LRRRRLLRLLL) (hr.symm ▸ cover3LRRRRLLRLLR)

private def cover3LRRRRLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-63 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 17) true)
              (Tree.split
                (Tree.witness (-48 / 5) true)
                (Tree.witness (-47 / 48) true)))
            (Tree.witness (-24 / 13) false)))
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-32 / 3) true)
                (Tree.witness (-1) true))
              (Tree.split
                (Tree.witness (-96 / 7) true)
                (Tree.witness (-1) true)))
            (Tree.split
              (Tree.witness (-192 / 19) true)
              (Tree.witness (-63 / 64) true)))))
      (Tree.witness (-1) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-24 / 13) false)
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (-96 / 7) true))
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (-16) true)))
                (Tree.witness (-1) true))
              (Tree.witness (-187 / 192) true))
            (Tree.witness (-1) true))))
      (Tree.witness (-1) true)))

private theorem cover3LRRRRLLRLR : Exterior true false false (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 0 cover3LRRRRLLRLRTree (by decide +kernel)


private theorem cover3LRRRRLLRL : Exterior true false false (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover3LRRRRLLRLL) (hr.symm ▸ cover3LRRRRLLRLR)

private def cover3LRRRRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-24) true)
        (Tree.witness (45 / 64) false))
      (Tree.split
        (Tree.split
          (Tree.witness (11 / 16) false)
          (Tree.witness (-48) true))
        (Tree.witness (11 / 16) false)))
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 7) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (41 / 64) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 11) true)
                  (Tree.witness (-1) true))
                (Tree.witness (-47 / 48) true)))
            (Tree.witness (29 / 48) false))
          (Tree.split
            (Tree.witness (-47 / 48) true)
            (Tree.split
              (Tree.witness (121 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-32) true)
                  (Tree.witness (-1) true))
                (Tree.witness (5 / 8) false))))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 13) true)
                  (Tree.witness (121 / 192) false))
                (Tree.witness (121 / 192) false))
              (Tree.split
                (Tree.witness (-16) true)
                (Tree.witness (-24 / 13) false)))
            (Tree.witness (115 / 192) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 7) true)
                (Tree.split
                  (Tree.witness (-24) true)
                  (Tree.split
                    (Tree.witness (31 / 48) false)
                    (Tree.split
                      (Tree.witness (-1) true)
                      (Tree.witness (121 / 192) false)))))
              (Tree.split
                (Tree.witness (-64 / 3) true)
                (Tree.split
                  (Tree.witness (-96 / 5) true)
                  (Tree.witness (-191 / 192) true))))
            (Tree.witness (-64) true)))
        (Tree.split
          (Tree.witness (119 / 192) false)
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.witness (39 / 64) false))))))

private theorem cover3LRRRRLLRR : Exterior true false false (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1)⟩ : Box) 4 cover3LRRRRLLRRTree (by decide +kernel)


private theorem cover3LRRRRLLR : Exterior true false false (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover3LRRRRLLRL) (hr.symm ▸ cover3LRRRRLLRR)


private theorem cover3LRRRRLL : Exterior true false false (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover3LRRRRLLL) (hr.symm ▸ cover3LRRRRLLR)

private def cover3LRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (11 / 16) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (127 / 192) false)
              (Tree.witness (-1) true))
            (Tree.witness (41 / 64) false))
          (Tree.split
            (Tree.split
              (Tree.witness (121 / 192) false)
              (Tree.witness (-1) true))
            (Tree.witness (-185 / 192) true))))
      (Tree.witness (121 / 192) false))
    (Tree.split
      (Tree.witness (-89 / 96) true)
      (Tree.witness (2 / 3) false)))

private theorem cover3LRRRRLR : Exterior true false false (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 cover3LRRRRLRTree (by decide +kernel)


private theorem cover3LRRRRL : Exterior true false false (⟨(-1), (-1 / 2), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1), (-1 / 2), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover3LRRRRLL) (hr.symm ▸ cover3LRRRRLR)

private def cover3LRRRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (137 / 192) false)
            (Tree.split
              (Tree.witness (-43 / 48) true)
              (Tree.witness (133 / 192) false)))
          (Tree.witness (-161 / 192) true))
        (Tree.witness (-163 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 29) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-187 / 192) true)
              (Tree.witness (39 / 64) false))
            (Tree.witness (-191 / 192) true)))
        (Tree.split
          (Tree.witness (-32 / 19) false)
          (Tree.witness (-47 / 48) true))))
    (Tree.split
      (Tree.witness (43 / 64) false)
      (Tree.witness (29 / 48) false)))

private theorem cover3LRRRRRLL : Exterior true false false (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) 3 cover3LRRRRRLLTree (by decide +kernel)

private def cover3LRRRRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-59 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.witness (71 / 96) false)
                (Tree.witness (-57 / 64) true))
              (Tree.witness (-59 / 64) true)))
          (Tree.split
            (Tree.witness (-89 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.witness (48) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-7 / 8) true)
                    (Tree.split
                      (Tree.witness (-59 / 64) true)
                      (Tree.witness (-96) true)))
                  (Tree.witness (-179 / 192) true)))
              (Tree.witness (-59 / 64) true))))
        (Tree.witness (-179 / 192) true))
      (Tree.witness (-59 / 64) true))
    (Tree.witness (-31 / 32) true))

private theorem cover3LRRRRRLRL : Exterior true false false (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1)⟩ : Box) 4 cover3LRRRRRLRLTree (by decide +kernel)

private def cover3LRRRRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (131 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-96) true)
              (Tree.split
                (Tree.witness (32) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (43 / 64) false)
                    (Tree.split
                      (Tree.witness (-175 / 192) true)
                      (Tree.witness (127 / 192) false)))
                  (Tree.witness (-181 / 192) true))))
            (Tree.witness (133 / 192) false)))
        (Tree.witness (131 / 192) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-27 / 32) true)
            (Tree.witness (11 / 16) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 5) true)
                (Tree.witness (-57 / 64) true))
              (Tree.witness (-89 / 96) true))
            (Tree.split
              (Tree.witness (192 / 5) true)
              (Tree.split
                (Tree.witness (21 / 32) false)
                (Tree.witness (-175 / 192) true)))))
        (Tree.witness (-163 / 192) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (119 / 192) false)
              (Tree.witness (-192 / 107) false))
            (Tree.witness (37 / 64) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-91 / 96) true)
                      (Tree.witness (59 / 96) false))
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-48) true)
                          (Tree.witness (-63 / 64) true))
                        (Tree.witness (-95 / 96) true))
                      (Tree.witness (-192) true)))
                  (Tree.witness (-47 / 48) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-181 / 192) true)
                    (Tree.split
                      (Tree.witness (-1) true)
                      (Tree.split
                        (Tree.witness (61 / 96) false)
                        (Tree.witness (-63 / 64) true))))
                  (Tree.witness (-1) true)))
              (Tree.witness (-32 / 17) false))
            (Tree.witness (39 / 64) false)))
        (Tree.split
          (Tree.witness (115 / 192) false)
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.witness (113 / 192) false))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-187 / 192) true)
            (Tree.witness (113 / 192) false))
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.split
              (Tree.split
                (Tree.witness (39 / 64) false)
                (Tree.witness (-95 / 96) true))
              (Tree.witness (-2) false))))
        (Tree.witness (-1) true))))

private theorem cover3LRRRRRLRR : Exterior true false false (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1)⟩ : Box) 4 cover3LRRRRRLRRTree (by decide +kernel)


private theorem cover3LRRRRRLR : Exterior true false false (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover3LRRRRRLRL) (hr.symm ▸ cover3LRRRRRLRR)


private theorem cover3LRRRRRL : Exterior true false false (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover3LRRRRRLL) (hr.symm ▸ cover3LRRRRRLR)

private def cover3LRRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-41 / 48) true)
        (Tree.witness (-187 / 192) true))
      (Tree.witness (119 / 192) false))
    (Tree.split
      (Tree.witness (-187 / 192) true)
      (Tree.witness (2 / 3) false)))

private theorem cover3LRRRRRR : Exterior true false false (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 cover3LRRRRRRTree (by decide +kernel)


private theorem cover3LRRRRR : Exterior true false false (⟨(-1 / 2), (0), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (0), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover3LRRRRRL) (hr.symm ▸ cover3LRRRRRR)


private theorem cover3LRRRR : Exterior true false false (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(-1 / 2), (0), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover3LRRRRL) (hr.symm ▸ cover3LRRRRR)


private theorem cover3LRRR : Exterior true false false (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover3LRRRL) (hr.symm ▸ cover3LRRRR)


private theorem cover3LRR : Exterior true false false (⟨(-1), (0), (0), (1), (0), (1), (-1), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (0), (1), (-1), (1), (-1), (1)⟩ : Box) 3 = (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (-1), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (0), (1), (-1), (1), (-1), (1)⟩ : Box) 3 = (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1), (0), (0), (1), (0), (1), (-1), (1), (-1), (1)⟩ : Box) 3 (hl.symm ▸ cover3LRRL) (hr.symm ▸ cover3LRRR)

public theorem cover3LRR_checked : Exterior true false false (⟨(-1), (0), (0), (1), (0), (1), (-1), (1), (-1), (1)⟩ : Box) := cover3LRR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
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
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (-60607241 / 100000000) true))))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-60607241 / 100000000) true)
                          (Tree.split
                            (Tree.witness (15679283 / 100000000) false)
                            (Tree.witness (-1638027 / 6250000) true)))
                        (Tree.witness (-60607241 / 100000000) true)))
                    (Tree.witness (-60607241 / 100000000) true))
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
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))))))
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
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-50000000 / 38852541) false)))
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true)))))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-99 / 256), (-395 / 1024), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-99 / 256), (-395 / 1024), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (25000000 / 5300587) true))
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
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRRLLLLL : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-395 / 1024), (-789 / 2048), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-365 / 2048), (-395 / 1024), (-789 / 2048), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRRLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRRLLLLRTree : Tree :=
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
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (25000000 / 5300587) true))))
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
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (15679283 / 100000000) false))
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
                (Tree.witness (5 / 32) false))))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRRLLLLR : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-789 / 2048), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-365 / 2048), (-789 / 2048), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRRLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRRLLLL : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-365 / 2048), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 1 = (⟨(-183 / 1024), (-365 / 2048), (-395 / 1024), (-789 / 2048), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-365 / 2048), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 1 = (⟨(-183 / 1024), (-365 / 2048), (-789 / 2048), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-365 / 2048), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRRLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRRLLLRTree : Tree :=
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
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRRLLLR : Exterior false true false (⟨(-365 / 2048), (-91 / 512), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-365 / 2048), (-91 / 512), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRRLLL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 0 = (⟨(-183 / 1024), (-365 / 2048), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 0 = (⟨(-365 / 2048), (-91 / 512), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRRLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRRLLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRRLLR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (263 / 1024), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (263 / 1024), (33 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRRLL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (131 / 512), (33 / 128)⟩ : Box) 4 = (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (131 / 512), (33 / 128)⟩ : Box) 4 = (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (131 / 512), (33 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRRLRTree : Tree :=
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
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.witness (15679283 / 100000000) false))))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false))))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRRLR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (591 / 1024), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (591 / 1024), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRRL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 3 = (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 3 = (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (591 / 1024), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRRRLLLLTree : Tree :=
  (Tree.split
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
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-1638027 / 6250000) true))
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
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (5 / 32) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRRRLLLL : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-395 / 1024), (-789 / 2048), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-365 / 2048), (-395 / 1024), (-789 / 2048), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRRRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRRRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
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
              (Tree.witness (-1638027 / 6250000) true)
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
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRRRLLLR : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-789 / 2048), (-197 / 512), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-365 / 2048), (-789 / 2048), (-197 / 512), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRRRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRRRLLL : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-365 / 2048), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 1 = (⟨(-183 / 1024), (-365 / 2048), (-395 / 1024), (-789 / 2048), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-365 / 2048), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 1 = (⟨(-183 / 1024), (-365 / 2048), (-789 / 2048), (-197 / 512), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-365 / 2048), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRRRLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (15679283 / 100000000) false))))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRRRLLR : Exterior false true false (⟨(-365 / 2048), (-91 / 512), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-365 / 2048), (-91 / 512), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRRRLL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 0 = (⟨(-183 / 1024), (-365 / 2048), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 0 = (⟨(-365 / 2048), (-91 / 512), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRRRLRTree : Tree :=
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
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-60607241 / 100000000) true)))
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
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-1638027 / 6250000) true)))))
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-1638027 / 6250000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRRRLR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (263 / 1024), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (263 / 1024), (33 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRRRL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (131 / 512), (33 / 128)⟩ : Box) 4 = (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (131 / 512), (33 / 128)⟩ : Box) 4 = (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (131 / 512), (33 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRRRRLLLTree : Tree :=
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
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true)))))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-60607241 / 100000000) true)))))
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
                (Tree.witness (15679283 / 100000000) false))))
          (Tree.witness (15679283 / 100000000) false)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRRRRLLL : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-395 / 1024), (-789 / 2048), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-365 / 2048), (-395 / 1024), (-789 / 2048), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRRRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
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
                  (Tree.split
                    (Tree.split
                      (Tree.witness (5 / 32) false)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-60607241 / 100000000) true)))))))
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
              (Tree.witness (-60607241 / 100000000) true)))))
      (Tree.witness (15679283 / 100000000) false))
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
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (15679283 / 100000000) false)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRRRRLLR : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-789 / 2048), (-197 / 512), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-365 / 2048), (-789 / 2048), (-197 / 512), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRRRRLL : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-365 / 2048), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 1 = (⟨(-183 / 1024), (-365 / 2048), (-395 / 1024), (-789 / 2048), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-365 / 2048), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 1 = (⟨(-183 / 1024), (-365 / 2048), (-789 / 2048), (-197 / 512), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-365 / 2048), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRRRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRRRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (15679283 / 100000000) false)
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRRRRLR : Exterior false true false (⟨(-365 / 2048), (-91 / 512), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-365 / 2048), (-91 / 512), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRRRRL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 0 = (⟨(-183 / 1024), (-365 / 2048), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 0 = (⟨(-365 / 2048), (-91 / 512), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRRRRRTree : Tree :=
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
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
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
                      (Tree.witness (-1638027 / 6250000) true))))))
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
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-1638027 / 6250000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRRRRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRRRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 4 = (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 4 = (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 3 = (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 3 = (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 2 = (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 2 = (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 1 = (⟨(-183 / 1024), (-91 / 512), (-99 / 256), (-395 / 1024), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 1 = (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRRR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRR_checked : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRR
private def cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-96 / 73) false)
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRRLL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 73) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-9 / 32) true)
                (Tree.witness (-96 / 73) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-61 / 96) true)
                  (Tree.witness (-4 / 3) false))
                (Tree.witness (-31 / 48) true))))
          (Tree.witness (-19 / 64) true))
        (Tree.split
          (Tree.witness (-192 / 145) false)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.witness (-192 / 145) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 145) false)
            (Tree.witness (-125 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-55 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 145) false)
                      (Tree.witness (-41 / 64) true))
                    (Tree.witness (-19 / 64) true))
                  (Tree.split
                    (Tree.witness (-4 / 3) false)
                    (Tree.witness (-19 / 64) true)))
                (Tree.witness (-4 / 3) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (-7 / 24) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-31 / 48) true)
                    (Tree.witness (-29 / 96) true))
                  (Tree.split
                    (Tree.witness (-31 / 48) true)
                    (Tree.witness (-19 / 64) true))))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-125 / 192) true)
                    (Tree.witness (-7 / 24) true))
                  (Tree.split
                    (Tree.witness (-31 / 48) true)
                    (Tree.witness (-7 / 24) true)))
                (Tree.witness (-41 / 64) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 73) false)
            (Tree.witness (-31 / 48) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-55 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-4 / 3) false)
                    (Tree.witness (-7 / 24) true))
                  (Tree.split
                    (Tree.witness (-192 / 145) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-192 / 145) false)))
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-31 / 48) true)
                    (Tree.witness (-7 / 24) true))
                  (Tree.split
                    (Tree.witness (-61 / 96) true)
                    (Tree.witness (-7 / 24) true)))
                (Tree.split
                  (Tree.witness (-61 / 96) true)
                  (Tree.split
                    (Tree.witness (-21 / 32) true)
                    (Tree.witness (-55 / 192) true))))))))
      (Tree.witness (-192 / 145) false)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRRLRL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-41 / 64) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-125 / 192) true))
              (Tree.witness (-125 / 192) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-7 / 24) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-53 / 192) true)
                (Tree.witness (-31 / 48) true))
              (Tree.witness (-31 / 48) true))
            (Tree.witness (-125 / 192) true))
          (Tree.witness (-7 / 24) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-19 / 64) true)
              (Tree.witness (-31 / 48) true))
            (Tree.witness (-31 / 48) true)))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-4 / 3) false)
            (Tree.witness (-61 / 96) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-55 / 192) true)
                (Tree.witness (-31 / 48) true))
              (Tree.witness (-31 / 48) true))
            (Tree.witness (-31 / 48) true)))
        (Tree.split
          (Tree.witness (-127 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-55 / 192) true)
                (Tree.split
                  (Tree.witness (-41 / 64) true)
                  (Tree.split
                    (Tree.witness (-21 / 32) true)
                    (Tree.witness (-19 / 64) true))))
              (Tree.split
                (Tree.split
                  (Tree.witness (-41 / 64) true)
                  (Tree.split
                    (Tree.witness (-21 / 32) true)
                    (Tree.witness (-55 / 192) true)))
                (Tree.witness (-21 / 32) true)))
            (Tree.witness (-41 / 64) true))))
      (Tree.witness (-125 / 192) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRRLRR : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-9 / 64), (-1 / 8), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRRLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 0 = (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 0 = (⟨(-9 / 64), (-1 / 8), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (11 / 16), (23 / 32), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (11 / 16), (23 / 32), (5 / 16), (3 / 8)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (11 / 16), (23 / 32), (5 / 16), (3 / 8)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (11 / 16), (23 / 32), (5 / 16), (3 / 8)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-64 / 49) false)
    (Tree.witness (-21 / 32) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRRRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (5 / 16), (11 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 145) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (-192 / 145) false)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.witness (-96 / 73) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 145) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-55 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 145) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-53 / 192) true))
                (Tree.witness (-192 / 145) false)))
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-4 / 3) false)
                      (Tree.witness (-31 / 48) true))
                    (Tree.witness (-7 / 24) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-4 / 3) false)
                      (Tree.witness (-41 / 64) true))
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-4 / 3) false)))))
        (Tree.split
          (Tree.witness (-192 / 145) false)
          (Tree.split
            (Tree.witness (-4 / 3) false)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 143) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-53 / 192) true))
                (Tree.witness (-4 / 3) false))))))
      (Tree.witness (-96 / 73) false)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRRRRL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (13 / 96) false)
          (Tree.witness (-7 / 24) true))
        (Tree.witness (13 / 96) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-21 / 32) true)
          (Tree.split
            (Tree.witness (-192 / 145) false)
            (Tree.split
              (Tree.witness (-7 / 24) true)
              (Tree.witness (-125 / 192) true))))
        (Tree.split
          (Tree.witness (-31 / 48) true)
          (Tree.split
            (Tree.witness (-9 / 32) true)
            (Tree.witness (13 / 96) false)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-21 / 32) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-55 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-21 / 32) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-53 / 192) true)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-21 / 32) true)
                    (Tree.witness (-55 / 192) true))
                  (Tree.split
                    (Tree.witness (-21 / 32) true)
                    (Tree.witness (-55 / 192) true)))
                (Tree.witness (-125 / 192) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-9 / 32) true)
                (Tree.witness (-125 / 192) true))
              (Tree.witness (-125 / 192) true))))
        (Tree.split
          (Tree.witness (-125 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.split
                (Tree.witness (13 / 96) false)
                (Tree.split
                  (Tree.witness (-31 / 48) true)
                  (Tree.witness (25 / 192) false))))
            (Tree.witness (25 / 192) false))))
      (Tree.split
        (Tree.witness (-31 / 48) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-4 / 3) false)
            (Tree.witness (-127 / 192) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRRRRR : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-9 / 64), (-1 / 8), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRRRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) 0 = (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) 0 = (⟨(-9 / 64), (-1 / 8), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 3 = (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (11 / 16), (23 / 32), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 3 = (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRRR)

public theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRR_checked : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRR
private def cover5RRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-2 / 3) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (-16 / 3) false))
          (Tree.witness (-131 / 192) true))
        (Tree.witness (-41 / 64) true)))
    (Tree.split
      (Tree.witness (-2 / 3) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 19) false)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-192 / 113) true)))
            (Tree.witness (-16 / 3) false))
          (Tree.witness (-133 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (-192 / 29) false))
          (Tree.witness (-47 / 64) true)))))

private theorem cover5RRRRL : Exterior false true false (⟨(0), (1), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false true false (⟨(0), (1), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 cover5RRRRLTree (by decide +kernel)

private def cover5RRRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (6) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 29) false)
                (Tree.witness (96 / 17) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (16 / 3) true)
                  (Tree.witness (-64 / 7) false)))
              (Tree.witness (-43 / 64) true)))
          (Tree.witness (-192 / 25) false)))
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 103) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (24 / 13) false)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (16 / 9) false))
                (Tree.witness (96 / 53) false))
              (Tree.witness (96 / 55) false)))
          (Tree.witness (25000000 / 5300587) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-151 / 192) true)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (-51 / 64) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (32 / 7) true))
              (Tree.witness (-151 / 192) true)))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-19 / 24) true)))
        (Tree.witness (-19 / 24) true))
      (Tree.split
        (Tree.witness (64 / 15) true)
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 37) false)
            (Tree.split
              (Tree.witness (48 / 29) false)
              (Tree.split
                (Tree.witness (-79 / 96) true)
                (Tree.witness (192 / 115) false))))
          (Tree.witness (64 / 15) true)))))

private theorem cover5RRRRRLLL : Exterior false true false (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) 3 cover5RRRRRLLLTree (by decide +kernel)

private def cover5RRRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-37 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 11) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-192 / 23) false)
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-13 / 24) true)
              (Tree.witness (48 / 11) true))
            (Tree.witness (-19 / 32) true))
          (Tree.witness (96 / 23) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 64) false)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (48 / 29) false)))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-192 / 19) false))
                (Tree.split
                  (Tree.witness (192 / 43) true)
                  (Tree.split
                    (Tree.witness (-7 / 192) false)
                    (Tree.witness (-192 / 17) false))))
              (Tree.witness (48 / 11) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-9 / 16) true)
                (Tree.witness (-53 / 96) true))
              (Tree.witness (-60607241 / 100000000) true))))))
    (Tree.split
      (Tree.witness (-3 / 4) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.witness (-133 / 192) true))
                (Tree.witness (192 / 47) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 23) true)
                  (Tree.witness (-25 / 32) true))
                (Tree.witness (96 / 25) true)))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-37 / 48) true)
                (Tree.split
                  (Tree.witness (48 / 13) true)
                  (Tree.witness (-3 / 4) true)))))
          (Tree.witness (192 / 47) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-3 / 4) true)
                (Tree.witness (8 / 5) false))
              (Tree.split
                (Tree.witness (-53 / 64) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (96 / 59) false)
                      (Tree.witness (-49 / 64) true))
                    (Tree.witness (-13 / 16) true))
                  (Tree.witness (-37 / 48) true))))
            (Tree.witness (-47 / 64) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-16) false)
              (Tree.witness (-83 / 96) true))
            (Tree.witness (-51 / 64) true))))))

private theorem cover5RRRRRLLR : Exterior false true false (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) 3 cover5RRRRRLLRTree (by decide +kernel)


private theorem cover5RRRRRLL : Exterior false true false (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover5RRRRRLLL) (hr.symm ▸ cover5RRRRRLLR)

private def cover5RRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-163 / 192) true))
        (Tree.witness (32 / 7) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (-35 / 48) true)))
            (Tree.witness (-192 / 25) false))
          (Tree.witness (-96 / 13) false))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 7) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 23) false)
                  (Tree.split
                    (Tree.witness (48 / 11) true)
                    (Tree.witness (-192 / 19) false)))
                (Tree.witness (-192 / 19) false)))
            (Tree.witness (-192 / 23) false))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-155 / 192) true)
            (Tree.witness (-192 / 19) false))
          (Tree.witness (-163 / 192) true))
        (Tree.witness (96 / 25) true))))

private theorem cover5RRRRRLR : Exterior false true false (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 cover5RRRRRLRTree (by decide +kernel)


private theorem cover5RRRRRL : Exterior false true false (⟨(0), (1 / 2), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 2), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover5RRRRRLL) (hr.symm ▸ cover5RRRRRLR)

private def cover5RRRRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-32 / 5) false)
                (Tree.witness (192 / 97) false))
              (Tree.split
                (Tree.witness (-77 / 96) true)
                (Tree.witness (192 / 103) false)))
            (Tree.witness (-96 / 11) false))
          (Tree.witness (-64 / 9) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 49) false)
              (Tree.split
                (Tree.witness (-19 / 24) true)
                (Tree.witness (96 / 49) false)))
            (Tree.witness (-48 / 5) false))
          (Tree.witness (-192 / 25) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (16 / 9) false)
          (Tree.split
            (Tree.witness (96 / 53) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 25) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 107) false)
                    (Tree.witness (-192 / 25) false))
                  (Tree.witness (192 / 109) false)))
              (Tree.witness (-192 / 19) false))))
        (Tree.split
          (Tree.witness (24 / 13) false)
          (Tree.split
            (Tree.witness (192 / 103) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 23) false)
                (Tree.witness (96 / 53) false))
              (Tree.witness (-32 / 3) false))))))
    (Tree.split
      (Tree.witness (-53 / 64) true)
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 121) false)
          (Tree.split
            (Tree.witness (-169 / 192) true)
            (Tree.witness (-192 / 11) false)))
        (Tree.witness (192 / 125) false))))

private theorem cover5RRRRRRLL : Exterior false true false (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) 3 cover5RRRRRRLLTree (by decide +kernel)

private def cover5RRRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (1 / 96) false))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-96 / 11) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1 / 96) false))
              (Tree.witness (-139 / 192) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-64 / 7) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (1 / 96) false)
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 96) false)
              (Tree.witness (-32 / 3) false))
            (Tree.split
              (Tree.witness (-7 / 192) false)
              (Tree.witness (-64 / 5) false))))
        (Tree.split
          (Tree.witness (-1 / 96) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1 / 32) false)
              (Tree.witness (-192 / 17) false))
            (Tree.split
              (Tree.witness (-13 / 192) false)
              (Tree.witness (-64 / 5) false))))))
    (Tree.split
      (Tree.witness (-5 / 6) true)
      (Tree.witness (-24) false)))

private theorem cover5RRRRRRLR : Exterior false true false (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) 3 cover5RRRRRRLRTree (by decide +kernel)


private theorem cover5RRRRRRL : Exterior false true false (⟨(1 / 2), (1), (0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(1 / 2), (1), (0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover5RRRRRRLL) (hr.symm ▸ cover5RRRRRRLR)

private def cover5RRRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-96 / 11) false)
      (Tree.witness (-7 / 8) true))
    (Tree.witness (-12) false))

private theorem cover5RRRRRRR : Exterior false true false (⟨(1 / 2), (1), (1 / 2), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(1 / 2), (1), (1 / 2), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 cover5RRRRRRRTree (by decide +kernel)


private theorem cover5RRRRRR : Exterior false true false (⟨(1 / 2), (1), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(1 / 2), (1), (0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(1 / 2), (1), (1 / 2), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(1 / 2), (1), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover5RRRRRRL) (hr.symm ▸ cover5RRRRRRR)


private theorem cover5RRRRR : Exterior false true false (⟨(0), (1), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(0), (1 / 2), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(1 / 2), (1), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover5RRRRRL) (hr.symm ▸ cover5RRRRRR)


private theorem cover5RRRR : Exterior false true false (⟨(0), (1), (0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1), (0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover5RRRRL) (hr.symm ▸ cover5RRRRR)

public theorem cover5RRRR_checked : Exterior false true false (⟨(0), (1), (0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) := cover5RRRR

end CFM.Six.PhaseCover
