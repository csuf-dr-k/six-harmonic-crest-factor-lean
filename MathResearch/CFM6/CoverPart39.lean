module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover2LRLRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (59 / 64) false)
              (Tree.witness (-1 / 3) true))
            (Tree.split
              (Tree.witness (11 / 12) false)
              (Tree.witness (57 / 64) false)))
          (Tree.witness (55 / 64) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (181 / 192) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (15 / 16) false)
                (Tree.witness (181 / 192) false))
              (Tree.witness (-31 / 96) true)))
          (Tree.witness (55 / 64) false)))
      (Tree.split
        (Tree.witness (11 / 12) false)
        (Tree.split
          (Tree.split
            (Tree.witness (187 / 192) false)
            (Tree.split
              (Tree.witness (179 / 192) false)
              (Tree.witness (-25 / 64) true)))
          (Tree.witness (7 / 8) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-11 / 32) true)
          (Tree.witness (57 / 64) false))
        (Tree.split
          (Tree.witness (-73 / 192) true)
          (Tree.split
            (Tree.witness (-23 / 64) true)
            (Tree.witness (71 / 96) false))))
      (Tree.split
        (Tree.split
          (Tree.witness (-79 / 192) true)
          (Tree.witness (173 / 192) false))
        (Tree.witness (-25 / 64) true))))

private theorem cover2LRLRLLLL : Exterior true false true (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 cover2LRLRLLLLTree (by decide +kernel)

private def cover2LRLRLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 15) true)
            (Tree.split
              (Tree.witness (77 / 96) false)
              (Tree.witness (-96 / 17) true)))
          (Tree.witness (-24 / 5) true))
        (Tree.split
          (Tree.witness (27 / 32) false)
          (Tree.split
            (Tree.witness (-64 / 13) true)
            (Tree.split
              (Tree.witness (131 / 192) false)
              (Tree.split
                (Tree.witness (-192 / 35) true)
                (Tree.witness (37 / 48) false))))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 19) true)
                (Tree.split
                  (Tree.witness (-96 / 55) false)
                  (Tree.witness (173 / 192) false)))
              (Tree.witness (-192 / 37) true))
            (Tree.split
              (Tree.witness (37 / 48) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 13) true)
                  (Tree.witness (51 / 64) false))
                (Tree.split
                  (Tree.witness (-17 / 48) true)
                  (Tree.witness (51 / 64) false)))))
          (Tree.split
            (Tree.witness (-12 / 7) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-32 / 7) true)
                  (Tree.witness (11 / 16) false))
                (Tree.witness (45 / 64) false))
              (Tree.witness (-96 / 17) true))))
        (Tree.split
          (Tree.witness (161 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 107) false)
              (Tree.witness (-192 / 103) false))
            (Tree.witness (35 / 48) false)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 35) true)
        (Tree.split
          (Tree.witness (167 / 192) false)
          (Tree.witness (-96 / 17) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-16 / 3) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 35) true)
                (Tree.split
                  (Tree.witness (-19 / 48) true)
                  (Tree.witness (55 / 64) false)))
              (Tree.witness (-192 / 31) true)))
          (Tree.witness (-192 / 35) true))
        (Tree.split
          (Tree.witness (167 / 192) false)
          (Tree.split
            (Tree.witness (-96 / 17) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-6) true)
                (Tree.split
                  (Tree.witness (-64 / 11) true)
                  (Tree.witness (49 / 64) false)))
              (Tree.witness (-32 / 5) true)))))))

private theorem cover2LRLRLLLRL : Exterior true false true (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) 4 cover2LRLRLLLRLTree (by decide +kernel)

private def cover2LRLRLLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (137 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-67 / 192) true)
                (Tree.witness (49 / 64) false))
              (Tree.split
                (Tree.witness (-3 / 8) true)
                (Tree.witness (143 / 192) false))))
          (Tree.split
            (Tree.witness (2 / 3) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-77 / 192) true)
                (Tree.witness (53 / 192) true))
              (Tree.witness (-37 / 96) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (2 / 3) false)
            (Tree.witness (-64 / 11) true))
          (Tree.witness (11 / 16) false)))
      (Tree.witness (23 / 32) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (131 / 192) false)
            (Tree.witness (-17 / 48) true))
          (Tree.witness (-35 / 96) true))
        (Tree.split
          (Tree.split
            (Tree.witness (61 / 96) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-16 / 3) true)
                (Tree.witness (43 / 64) false))
              (Tree.witness (67 / 96) false)))
          (Tree.witness (61 / 96) false)))
      (Tree.witness (133 / 192) false)))

private theorem cover2LRLRLLLRRL : Exterior true false true (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 0 cover2LRLRLLLRRLTree (by decide +kernel)

private def cover2LRLRLLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 11) true)
              (Tree.witness (-3 / 8) true))
            (Tree.witness (-19 / 48) true))
          (Tree.witness (-79 / 192) true))
        (Tree.witness (-192 / 31) true))
      (Tree.split
        (Tree.split
          (Tree.witness (51 / 64) false)
          (Tree.split
            (Tree.witness (37 / 48) false)
            (Tree.witness (155 / 192) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 29) true)
              (Tree.split
                (Tree.witness (-64 / 11) true)
                (Tree.witness (67 / 96) false)))
            (Tree.witness (-32 / 5) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (23 / 32) false)
                  (Tree.witness (-6) true))
                (Tree.witness (5 / 24) true))
              (Tree.witness (133 / 192) false))
            (Tree.split
              (Tree.witness (-96 / 13) true)
              (Tree.split
                (Tree.witness (-192 / 29) true)
                (Tree.witness (139 / 192) false)))))))
    (Tree.split
      (Tree.split
        (Tree.witness (-77 / 192) true)
        (Tree.split
          (Tree.witness (-192 / 29) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-5 / 12) true)
                (Tree.split
                  (Tree.witness (-27 / 64) true)
                  (Tree.witness (-192 / 31) true)))
              (Tree.witness (-13 / 32) true))
            (Tree.witness (-83 / 192) true))))
      (Tree.split
        (Tree.witness (151 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.witness (73 / 96) false)
            (Tree.split
              (Tree.witness (-64 / 9) true)
              (Tree.split
                (Tree.witness (-48 / 7) true)
                (Tree.witness (71 / 96) false))))
          (Tree.split
            (Tree.witness (43 / 64) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 25) true)
                (Tree.witness (17 / 24) false))
              (Tree.split
                (Tree.witness (-27 / 64) true)
                (Tree.witness (67 / 96) false))))))))

private theorem cover2LRLRLLLRRR : Exterior true false true (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 0 cover2LRLRLLLRRRTree (by decide +kernel)


private theorem cover2LRLRLLLRR : Exterior true false true (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover2LRLRLLLRRL) (hr.symm ▸ cover2LRLRLLLRRR)


private theorem cover2LRLRLLLR : Exterior true false true (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover2LRLRLLLRL) (hr.symm ▸ cover2LRLRLLLRR)


private theorem cover2LRLRLLL : Exterior true false true (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover2LRLRLLLL) (hr.symm ▸ cover2LRLRLLLR)

private def cover2LRLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (83 / 96) false)
      (Tree.split
        (Tree.witness (35 / 48) false)
        (Tree.witness (51 / 64) false)))
    (Tree.split
      (Tree.split
        (Tree.witness (151 / 192) false)
        (Tree.witness (41 / 48) false))
      (Tree.witness (143 / 192) false)))

private theorem cover2LRLRLLR : Exterior true false true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 cover2LRLRLLRTree (by decide +kernel)


private theorem cover2LRLRLL : Exterior true false true (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover2LRLRLLL) (hr.symm ▸ cover2LRLRLLR)

private def cover2LRLRLRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-65 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-21 / 64) true)
              (Tree.witness (7 / 8) false))
            (Tree.split
              (Tree.witness (-67 / 192) true)
              (Tree.split
                (Tree.witness (-65 / 192) true)
                (Tree.split
                  (Tree.witness (-192 / 113) false)
                  (Tree.witness (-67 / 192) true)))))
          (Tree.split
            (Tree.split
              (Tree.witness (-35 / 96) true)
              (Tree.witness (43 / 48) false))
            (Tree.witness (-65 / 192) true)))
        (Tree.witness (-35 / 96) true)))
    (Tree.witness (43 / 48) false))

private theorem cover2LRLRLRLLLLL : Exterior true false true (⟨(-1 / 2), (-1 / 4), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 2), (-1 / 4), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 1 cover2LRLRLRLLLLLTree (by decide +kernel)

private def cover2LRLRLRLLLLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-35 / 96) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-35 / 96) true)
            (Tree.split
              (Tree.witness (-67 / 192) true)
              (Tree.split
                (Tree.witness (-12 / 7) false)
                (Tree.witness (-35 / 96) true))))
          (Tree.split
            (Tree.witness (-3 / 8) true)
            (Tree.split
              (Tree.witness (-17 / 48) true)
              (Tree.split
                (Tree.witness (-16 / 9) false)
                (Tree.witness (-3 / 8) true)))))
        (Tree.witness (-35 / 96) true))
      (Tree.witness (-19 / 48) true)))

private theorem cover2LRLRLRLLLLRL : Exterior true false true (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 2 cover2LRLRLRLLLLRLTree (by decide +kernel)

private def cover2LRLRLRLLLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (179 / 192) false)
        (Tree.split
          (Tree.witness (-21 / 64) true)
          (Tree.witness (181 / 192) false)))
      (Tree.split
        (Tree.witness (-31 / 96) true)
        (Tree.split
          (Tree.witness (-3 / 8) true)
          (Tree.witness (181 / 192) false))))
    (Tree.witness (-71 / 192) true))

private theorem cover2LRLRLRLLLLRRL : Exterior true false true (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 3 cover2LRLRLRLLLLRRLTree (by decide +kernel)

private def cover2LRLRLRLLLLRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (175 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.witness (55 / 64) false)
            (Tree.witness (-192 / 107) false))
          (Tree.witness (53 / 64) false)))
      (Tree.witness (5 / 6) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-21 / 64) true)
                (Tree.witness (169 / 192) false))
              (Tree.witness (1 / 192) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-17 / 48) true)
                (Tree.witness (175 / 192) false))
              (Tree.split
                (Tree.witness (-67 / 192) true)
                (Tree.split
                  (Tree.witness (-65 / 192) true)
                  (Tree.split
                    (Tree.witness (-31 / 32) true)
                    (Tree.witness (-17 / 48) true))))))
          (Tree.witness (-23 / 64) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 109) false)
                (Tree.witness (-179 / 192) true))
              (Tree.witness (-61 / 64) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-16 / 9) false)
                (Tree.split
                  (Tree.witness (89 / 96) false)
                  (Tree.witness (-192 / 109) false)))
              (Tree.split
                (Tree.witness (-64 / 35) false)
                (Tree.witness (-31 / 32) true))))
          (Tree.split
            (Tree.witness (1 / 192) false)
            (Tree.witness (-11 / 32) true))))
      (Tree.split
        (Tree.witness (89 / 96) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-187 / 192) true)
            (Tree.split
              (Tree.witness (41 / 48) false)
              (Tree.witness (-1) true)))
          (Tree.witness (157 / 192) false)))))

private theorem cover2LRLRLRLLLLRRRLL : Exterior true false true (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1), (-3 / 4)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1), (-3 / 4)⟩ : Box) 0 cover2LRLRLRLLLLRRRLLTree (by decide +kernel)

private def cover2LRLRLRLLLLRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-11 / 32) true)
        (Tree.split
          (Tree.witness (185 / 192) false)
          (Tree.witness (-35 / 96) true)))
      (Tree.witness (7 / 8) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-11 / 32) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-24 / 13) false)
              (Tree.split
                (Tree.witness (-24 / 13) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-64 / 35) false)
                    (Tree.witness (-35 / 96) true))
                  (Tree.witness (-96 / 53) false))))
            (Tree.witness (-64 / 33) false))
          (Tree.witness (-3 / 8) true)))
      (Tree.split
        (Tree.witness (181 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (57 / 64) false)
              (Tree.witness (-23 / 24) true))
            (Tree.split
              (Tree.witness (173 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (91 / 96) false)
                  (Tree.witness (-192 / 101) false))
                (Tree.witness (175 / 192) false))))
          (Tree.split
            (Tree.witness (29 / 32) false)
            (Tree.witness (59 / 64) false))))))

private theorem cover2LRLRLRLLLLRRRLR : Exterior true false true (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) 0 cover2LRLRLRLLLLRRRLRTree (by decide +kernel)


private theorem cover2LRLRLRLLLLRRRL : Exterior true false true (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1), (-1 / 2)⟩ : Box) 4 = (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1), (-1 / 2)⟩ : Box) 4 = (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1), (-1 / 2)⟩ : Box) 4 (hl.symm ▸ cover2LRLRLRLLLLRRRLL) (hr.symm ▸ cover2LRLRLRLLLLRRRLR)

private def cover2LRLRLRLLLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-21 / 64) true)
      (Tree.witness (-1 / 96) false))
    (Tree.witness (-71 / 192) true))

private theorem cover2LRLRLRLLLLRRRR : Exterior true false true (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (-1), (-1 / 2)⟩ : Box) 4 cover2LRLRLRLLLLRRRRTree (by decide +kernel)


private theorem cover2LRLRLRLLLLRRR : Exterior true false true (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 3 = (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 3 = (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 3 (hl.symm ▸ cover2LRLRLRLLLLRRRL) (hr.symm ▸ cover2LRLRLRLLLLRRRR)


private theorem cover2LRLRLRLLLLRR : Exterior true false true (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 2 = (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 2 = (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 2 (hl.symm ▸ cover2LRLRLRLLLLRRL) (hr.symm ▸ cover2LRLRLRLLLLRRR)


private theorem cover2LRLRLRLLLLR : Exterior true false true (⟨(-1 / 4), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 4), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 1 (hl.symm ▸ cover2LRLRLRLLLLRL) (hr.symm ▸ cover2LRLRLRLLLLRR)


private theorem cover2LRLRLRLLLL : Exterior true false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(-1 / 2), (-1 / 4), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(-1 / 4), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 0 (hl.symm ▸ cover2LRLRLRLLLLL) (hr.symm ▸ cover2LRLRLRLLLLR)

private def cover2LRLRLRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-77 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-67 / 192) true)
            (Tree.witness (-5 / 12) true))
          (Tree.witness (-41 / 96) true)))
      (Tree.witness (43 / 48) false))
    (Tree.split
      (Tree.witness (-5 / 12) true)
      (Tree.split
        (Tree.witness (-71 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (179 / 192) false)
              (Tree.split
                (Tree.witness (-73 / 192) true)
                (Tree.witness (91 / 96) false)))
            (Tree.witness (181 / 192) false))
          (Tree.witness (-79 / 192) true)))))

private theorem cover2LRLRLRLLLR : Exterior true false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 cover2LRLRLRLLLRTree (by decide +kernel)


private theorem cover2LRLRLRLLL : Exterior true false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover2LRLRLRLLLL) (hr.symm ▸ cover2LRLRLRLLLR)

private def cover2LRLRLRLLRTree : Tree :=
  (Tree.witness (-35 / 96) true)

private theorem cover2LRLRLRLLR : Exterior true false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) 4 cover2LRLRLRLLRTree (by decide +kernel)


private theorem cover2LRLRLRLL : Exterior true false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover2LRLRLRLLL) (hr.symm ▸ cover2LRLRLRLLR)

private def cover2LRLRLRLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-64 / 35) false)
        (Tree.split
          (Tree.split
            (Tree.witness (151 / 192) false)
            (Tree.split
              (Tree.witness (-23 / 64) true)
              (Tree.witness (47 / 64) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-73 / 192) true)
              (Tree.split
                (Tree.witness (-3 / 8) true)
                (Tree.split
                  (Tree.witness (-96 / 53) false)
                  (Tree.witness (-3 / 8) true))))
            (Tree.witness (-23 / 64) true))))
      (Tree.witness (-192 / 107) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (149 / 192) false)
            (Tree.split
              (Tree.witness (-16 / 9) false)
              (Tree.witness (143 / 192) false)))
          (Tree.split
            (Tree.witness (167 / 192) false)
            (Tree.split
              (Tree.witness (-24 / 13) false)
              (Tree.witness (5 / 6) false))))
        (Tree.witness (149 / 192) false))
      (Tree.split
        (Tree.witness (-96 / 55) false)
        (Tree.split
          (Tree.witness (31 / 48) false)
          (Tree.split
            (Tree.witness (45 / 64) false)
            (Tree.witness (-32 / 17) false))))))

private theorem cover2LRLRLRLRLLL : Exterior true false true (⟨(-1 / 2), (-1 / 4), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 2), (-1 / 4), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 1 cover2LRLRLRLRLLLTree (by decide +kernel)

private def cover2LRLRLRLRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-64 / 35) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-3 / 8) true)
            (Tree.split
              (Tree.witness (-3 / 8) true)
              (Tree.split
                (Tree.witness (-64 / 37) false)
                (Tree.witness (-3 / 8) true))))
          (Tree.split
            (Tree.witness (-37 / 96) true)
            (Tree.split
              (Tree.witness (-73 / 192) true)
              (Tree.split
                (Tree.witness (-192 / 109) false)
                (Tree.witness (-37 / 96) true)))))
        (Tree.witness (-73 / 192) true)))
    (Tree.witness (-192 / 107) false))

private theorem cover2LRLRLRLRLLRL : Exterior true false true (⟨(-1 / 4), (0), (0), (1 / 4), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 4), (0), (0), (1 / 4), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 2 cover2LRLRLRLRLLRLTree (by decide +kernel)

private def cover2LRLRLRLRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-16 / 9) false)
            (Tree.witness (19 / 24) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 55) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (49 / 64) false)
                    (Tree.witness (-91 / 96) true))
                  (Tree.witness (-192 / 103) false)))
              (Tree.witness (-64 / 37) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-191 / 192) true)
                (Tree.witness (25 / 32) false))
              (Tree.witness (-1) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 35) false)
            (Tree.split
              (Tree.witness (169 / 192) false)
              (Tree.witness (-192 / 107) false)))
          (Tree.split
            (Tree.witness (-192 / 103) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 103) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (77 / 96) false)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-1) true)
                          (Tree.witness (-17 / 48) true))
                        (Tree.witness (-1) true))
                      (Tree.witness (-1) true)))
                  (Tree.split
                    (Tree.witness (167 / 192) false)
                    (Tree.split
                      (Tree.witness (-48 / 25) false)
                      (Tree.witness (85 / 96) false)))))
              (Tree.witness (-64 / 35) false)))))
      (Tree.split
        (Tree.split
          (Tree.witness (137 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1 / 96) false)
              (Tree.witness (3 / 4) false))
            (Tree.witness (17 / 24) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-3 / 8) true)
              (Tree.witness (-64 / 33) false))
            (Tree.witness (145 / 192) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-37 / 96) true)
              (Tree.split
                (Tree.witness (-24 / 13) false)
                (Tree.witness (-25 / 64) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (73 / 96) false)
                  (Tree.witness (-71 / 192) true))
                (Tree.witness (-25 / 64) true))
              (Tree.split
                (Tree.witness (-48 / 25) false)
                (Tree.witness (23 / 32) false)))))))
    (Tree.split
      (Tree.witness (-192 / 109) false)
      (Tree.split
        (Tree.witness (45 / 64) false)
        (Tree.witness (-32 / 17) false))))

private theorem cover2LRLRLRLRLLRR : Exterior true false true (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 2 cover2LRLRLRLRLLRRTree (by decide +kernel)


private theorem cover2LRLRLRLRLLR : Exterior true false true (⟨(-1 / 4), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(-1 / 4), (0), (0), (1 / 4), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 4), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 1 (hl.symm ▸ cover2LRLRLRLRLLRL) (hr.symm ▸ cover2LRLRLRLRLLRR)


private theorem cover2LRLRLRLRLL : Exterior true false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(-1 / 2), (-1 / 4), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(-1 / 4), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 0 (hl.symm ▸ cover2LRLRLRLRLLL) (hr.symm ▸ cover2LRLRLRLRLLR)

private def cover2LRLRLRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 17) true)
              (Tree.split
                (Tree.witness (-96 / 17) true)
                (Tree.witness (-64 / 33) false)))
            (Tree.split
              (Tree.witness (-64 / 11) true)
              (Tree.split
                (Tree.witness (-7 / 16) true)
                (Tree.witness (61 / 64) false))))
          (Tree.witness (-73 / 192) true))
        (Tree.split
          (Tree.witness (-96 / 49) false)
          (Tree.split
            (Tree.witness (-48 / 25) false)
            (Tree.witness (-32 / 5) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (61 / 64) false)
          (Tree.split
            (Tree.witness (163 / 192) false)
            (Tree.witness (161 / 192) false)))
        (Tree.split
          (Tree.witness (-64 / 31) false)
          (Tree.split
            (Tree.witness (-96 / 47) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-32 / 5) true)
                (Tree.witness (157 / 192) false))
              (Tree.witness (-32 / 15) false))))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 33) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-91 / 192) true)
                (Tree.split
                  (Tree.witness (-89 / 192) true)
                  (Tree.witness (-192 / 97) false)))
              (Tree.witness (-11 / 24) true)))
          (Tree.witness (-41 / 96) true))
        (Tree.witness (-96 / 47) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 31) false)
            (Tree.split
              (Tree.witness (91 / 96) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-7 / 16) true)
                  (Tree.witness (-192 / 95) false))
                (Tree.split
                  (Tree.witness (59 / 64) false)
                  (Tree.witness (-48 / 23) false)))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-37 / 96) true)
                (Tree.witness (79 / 96) false))
              (Tree.split
                (Tree.witness (-13 / 32) true)
                (Tree.split
                  (Tree.witness (-77 / 192) true)
                  (Tree.split
                    (Tree.witness (-192 / 97) false)
                    (Tree.witness (-79 / 192) true)))))
            (Tree.split
              (Tree.split
                (Tree.witness (-29 / 64) true)
                (Tree.witness (53 / 64) false))
              (Tree.witness (-83 / 192) true))))
        (Tree.witness (-64 / 31) false))))

private theorem cover2LRLRLRLRLR : Exterior true false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 cover2LRLRLRLRLRTree (by decide +kernel)


private theorem cover2LRLRLRLRL : Exterior true false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover2LRLRLRLRLL) (hr.symm ▸ cover2LRLRLRLRLR)

private def cover2LRLRLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-71 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (119 / 192) false)
              (Tree.split
                (Tree.witness (131 / 192) false)
                (Tree.split
                  (Tree.witness (-25 / 64) true)
                  (Tree.witness (125 / 192) false))))
            (Tree.witness (29 / 48) false)))
        (Tree.witness (131 / 192) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-13 / 32) true)
          (Tree.split
            (Tree.split
              (Tree.witness (21 / 32) false)
              (Tree.witness (-35 / 96) true))
            (Tree.witness (-3 / 8) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (127 / 192) false)
              (Tree.witness (-73 / 192) true))
            (Tree.witness (-37 / 96) true))
          (Tree.witness (131 / 192) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-85 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-79 / 192) true)
                  (Tree.split
                    (Tree.witness (-5 / 12) true)
                    (Tree.witness (-192 / 97) false)))
                (Tree.witness (-77 / 192) true))
              (Tree.witness (-41 / 96) true))
            (Tree.witness (-83 / 192) true)))
        (Tree.split
          (Tree.witness (-73 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (23 / 32) false)
                    (Tree.witness (-192 / 95) false))
                  (Tree.witness (2 / 3) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-13 / 32) true)
                    (Tree.witness (-96 / 49) false))
                  (Tree.witness (43 / 64) false)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-83 / 192) true)
                    (Tree.witness (-64 / 29) false))
                  (Tree.witness (143 / 192) false))
                (Tree.split
                  (Tree.witness (-79 / 192) true)
                  (Tree.witness (25 / 32) false))))
            (Tree.split
              (Tree.witness (31 / 48) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-29 / 64) true)
                  (Tree.witness (133 / 192) false))
                (Tree.witness (-43 / 96) true))))))
      (Tree.split
        (Tree.witness (-27 / 64) true)
        (Tree.split
          (Tree.witness (-41 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 31) false)
                  (Tree.witness (17 / 24) false))
                (Tree.split
                  (Tree.witness (-19 / 48) true)
                  (Tree.split
                    (Tree.witness (-13 / 32) true)
                    (Tree.witness (-192 / 97) false))))
              (Tree.witness (-16 / 7) false))
            (Tree.witness (-13 / 32) true))))))

private theorem cover2LRLRLRLRR : Exterior true false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) 4 cover2LRLRLRLRRTree (by decide +kernel)


private theorem cover2LRLRLRLR : Exterior true false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover2LRLRLRLRL) (hr.symm ▸ cover2LRLRLRLRR)


private theorem cover2LRLRLRL : Exterior true false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover2LRLRLRLL) (hr.symm ▸ cover2LRLRLRLR)

private def cover2LRLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (173 / 192) false)
      (Tree.witness (173 / 192) false))
    (Tree.split
      (Tree.split
        (Tree.witness (137 / 192) false)
        (Tree.split
          (Tree.witness (-17 / 48) true)
          (Tree.witness (45 / 64) false)))
      (Tree.split
        (Tree.witness (163 / 192) false)
        (Tree.witness (-19 / 48) true))))

private theorem cover2LRLRLRRL : Exterior true false true (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 cover2LRLRLRRLTree (by decide +kernel)

private def cover2LRLRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (37 / 48) false)
          (Tree.split
            (Tree.split
              (Tree.witness (127 / 192) false)
              (Tree.witness (-192 / 101) false))
            (Tree.witness (61 / 96) false)))
        (Tree.witness (45 / 64) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (151 / 192) false)
              (Tree.split
                (Tree.witness (157 / 192) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (29 / 32) false)
                    (Tree.witness (-1) true))
                  (Tree.witness (41 / 48) false))))
            (Tree.witness (3 / 4) false))
          (Tree.split
            (Tree.witness (-95 / 96) true)
            (Tree.witness (131 / 192) false)))
        (Tree.split
          (Tree.witness (149 / 192) false)
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.witness (59 / 96) false)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (161 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 47) false)
              (Tree.witness (57 / 64) false))
            (Tree.witness (13 / 16) false)))
        (Tree.witness (53 / 64) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (55 / 64) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (173 / 192) false)
                    (Tree.witness (-192 / 97) false))
                  (Tree.witness (85 / 96) false)))
              (Tree.witness (29 / 32) false))
            (Tree.split
              (Tree.witness (53 / 64) false)
              (Tree.witness (5 / 6) false)))
          (Tree.split
            (Tree.witness (-48 / 23) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-2) false)
                  (Tree.witness (45 / 64) false))
                (Tree.witness (-48 / 23) false))
              (Tree.witness (-96 / 43) false))))
        (Tree.split
          (Tree.witness (83 / 96) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 97) false)
                  (Tree.witness (19 / 24) false))
                (Tree.witness (-1) true))
              (Tree.split
                (Tree.witness (41 / 48) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (7 / 8) false)
                    (Tree.witness (-192 / 95) false))
                  (Tree.split
                    (Tree.witness (5 / 6) false)
                    (Tree.witness (-64 / 31) false)))))
            (Tree.split
              (Tree.witness (45 / 64) false)
              (Tree.witness (77 / 96) false)))))))

private theorem cover2LRLRLRRRL : Exterior true false true (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) 4 cover2LRLRLRRRLTree (by decide +kernel)

private def cover2LRLRLRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (21 / 32) false)
    (Tree.split
      (Tree.witness (47 / 64) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (73 / 96) false)
              (Tree.witness (-41 / 96) true))
            (Tree.witness (-41 / 96) true))
          (Tree.split
            (Tree.split
              (Tree.witness (133 / 192) false)
              (Tree.split
                (Tree.witness (3 / 4) false)
                (Tree.split
                  (Tree.witness (-16 / 7) false)
                  (Tree.witness (3 / 4) false))))
            (Tree.split
              (Tree.witness (39 / 64) false)
              (Tree.split
                (Tree.witness (11 / 16) false)
                (Tree.witness (-27 / 64) true)))))
        (Tree.witness (35 / 48) false))))

private theorem cover2LRLRLRRRR : Exterior true false true (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) 4 cover2LRLRLRRRRTree (by decide +kernel)


private theorem cover2LRLRLRRR : Exterior true false true (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover2LRLRLRRRL) (hr.symm ▸ cover2LRLRLRRRR)


private theorem cover2LRLRLRR : Exterior true false true (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover2LRLRLRRL) (hr.symm ▸ cover2LRLRLRRR)


private theorem cover2LRLRLR : Exterior true false true (⟨(-1 / 2), (0), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 2), (0), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover2LRLRLRL) (hr.symm ▸ cover2LRLRLRR)


private theorem cover2LRLRL : Exterior true false true (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(-1 / 2), (0), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover2LRLRLL) (hr.symm ▸ cover2LRLRLR)

private def cover2LRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (181 / 192) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (63 / 64) false)
            (Tree.split
              (Tree.witness (-192 / 23) true)
              (Tree.witness (167 / 192) false)))
          (Tree.witness (161 / 192) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 7) true)
              (Tree.split
                (Tree.witness (19 / 24) false)
                (Tree.witness (-64 / 7) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-31 / 64) true)
                (Tree.witness (-192 / 23) true))
              (Tree.split
                (Tree.witness (149 / 192) false)
                (Tree.witness (-192 / 17) true))))
          (Tree.witness (77 / 96) false))))
    (Tree.witness (79 / 96) false))

private theorem cover2LRLRRL : Exterior true false true (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true false true (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 cover2LRLRRLTree (by decide +kernel)

private def cover2LRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (29 / 32) false)
          (Tree.witness (-89 / 192) true))
        (Tree.witness (167 / 192) false))
      (Tree.split
        (Tree.witness (-31 / 64) true)
        (Tree.witness (57 / 64) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (89 / 96) false)
                (Tree.witness (-47 / 96) true))
              (Tree.witness (-192 / 23) true))
            (Tree.witness (175 / 192) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-101 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-64 / 9) true)
                    (Tree.split
                      (Tree.witness (-13 / 24) true)
                      (Tree.split
                        (Tree.witness (-35 / 64) true)
                        (Tree.witness (-192 / 97) false))))
                  (Tree.witness (-113 / 192) true))
                (Tree.witness (-47 / 96) true)))
            (Tree.split
              (Tree.witness (91 / 96) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (61 / 64) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (23 / 24) false)
                        (Tree.witness (-2) false))
                      (Tree.split
                        (Tree.witness (175 / 192) false)
                        (Tree.witness (-96 / 47) false))))
                  (Tree.witness (29 / 32) false))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-95 / 192) true)
                        (Tree.witness (-192 / 91) false))
                      (Tree.witness (7 / 8) false))
                    (Tree.witness (-192 / 85) false))
                  (Tree.witness (43 / 48) false))))))
        (Tree.split
          (Tree.witness (55 / 64) false)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (163 / 192) false))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-31 / 64) true)
            (Tree.split
              (Tree.witness (-23 / 48) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-32 / 3) true)
                    (Tree.split
                      (Tree.witness (-31 / 64) true)
                      (Tree.witness (37 / 48) false)))
                  (Tree.witness (19 / 24) false))
                (Tree.witness (-23 / 48) true))))
          (Tree.witness (-91 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-7 / 12) true)
            (Tree.witness (145 / 192) false))
          (Tree.witness (-115 / 192) true)))))

private theorem cover2LRLRRRL : Exterior true false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 cover2LRLRRRLTree (by decide +kernel)

private def cover2LRLRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (85 / 96) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (27 / 32) false)
          (Tree.split
            (Tree.split
              (Tree.witness (55 / 64) false)
              (Tree.split
                (Tree.witness (59 / 64) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (157 / 192) false)
                    (Tree.split
                      (Tree.witness (-96 / 41) false)
                      (Tree.witness (53 / 64) false)))
                  (Tree.witness (155 / 192) false))))
            (Tree.witness (83 / 96) false)))
        (Tree.witness (155 / 192) false))
      (Tree.split
        (Tree.split
          (Tree.witness (143 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-23 / 48) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (145 / 192) false)
                    (Tree.split
                      (Tree.witness (-48 / 19) false)
                      (Tree.witness (73 / 96) false)))
                  (Tree.witness (149 / 192) false))
                (Tree.witness (-91 / 192) true)))
            (Tree.witness (143 / 192) false)))
        (Tree.witness (143 / 192) false))))

private theorem cover2LRLRRRR : Exterior true false true (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 cover2LRLRRRRTree (by decide +kernel)


private theorem cover2LRLRRR : Exterior true false true (⟨(-1 / 2), (0), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 2), (0), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover2LRLRRRL) (hr.symm ▸ cover2LRLRRRR)


private theorem cover2LRLRR : Exterior true false true (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(-1 / 2), (0), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover2LRLRRL) (hr.symm ▸ cover2LRLRRR)


private theorem cover2LRLR : Exterior true false true (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover2LRLRL) (hr.symm ▸ cover2LRLRR)

public theorem cover2LRLR_checked : Exterior true false true (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (-1), (1)⟩ : Box) := cover2LRLR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLLLLTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLLLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (192 / 41) true)))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (-1638027 / 6250000) true)))))
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (-17 / 64) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-17 / 64) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-17 / 64) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.split
                        (Tree.witness (-50000000 / 38852541) false)
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.witness (-50000000 / 38852541) false)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-1638027 / 6250000) true))))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLLLRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (37 / 64), (149 / 256), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (37 / 64), (149 / 256), (17 / 64), (35 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (-1638027 / 6250000) true)))))
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-17 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-17 / 64) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-50000000 / 38852541) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.split
                        (Tree.witness (-50000000 / 38852541) false)
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.witness (-50000000 / 38852541) false)))
                (Tree.split
                  (Tree.witness (-17 / 64) true)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.split
                  (Tree.witness (-17 / 64) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.witness (-50000000 / 38852541) false))))
              (Tree.witness (-1638027 / 6250000) true))))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLLLRR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (149 / 256), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (149 / 256), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLLLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) 3 = (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (37 / 64), (149 / 256), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) 3 = (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (149 / 256), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) 2 = (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) 2 = (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLLRLTree : Tree :=
  (Tree.witness (25000000 / 5300587) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLLRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192 / 41) true)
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

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLLRRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (37 / 64), (149 / 256), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (37 / 64), (149 / 256), (17 / 64), (35 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLLRRRLLTree : Tree :=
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
                  (Tree.witness (-192 / 149) false)))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (192 / 41) true))
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (-17 / 64) true))))
    (Tree.witness (25000000 / 5300587) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLLRRRLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (149 / 256), (75 / 128), (17 / 64), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (149 / 256), (75 / 128), (17 / 64), (69 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLLRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLLRRRLRTree : Tree :=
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
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 149) false)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-50000000 / 38852541) false)
                      (Tree.witness (-60607241 / 100000000) true))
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
                      (Tree.witness (-60607241 / 100000000) true))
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
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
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
              (Tree.witness (-192 / 149) false)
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
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (25000000 / 5300587) true)))))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.witness (-39 / 64) true)))))))
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (25000000 / 5300587) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLLRRRLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (149 / 256), (75 / 128), (17 / 64), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (149 / 256), (75 / 128), (17 / 64), (69 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLLRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLLRRRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (149 / 256), (75 / 128), (17 / 64), (69 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (149 / 256), (75 / 128), (17 / 64), (69 / 256)⟩ : Box) 0 = (⟨(-23 / 128), (-91 / 512), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (149 / 256), (75 / 128), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (149 / 256), (75 / 128), (17 / 64), (69 / 256)⟩ : Box) 0 = (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (149 / 256), (75 / 128), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (149 / 256), (75 / 128), (17 / 64), (69 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLLRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLLRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (-17 / 64) true)
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLLRRRR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (149 / 256), (75 / 128), (69 / 256), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (149 / 256), (75 / 128), (69 / 256), (35 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLLRRR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (149 / 256), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (149 / 256), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (149 / 256), (75 / 128), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (149 / 256), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (149 / 256), (75 / 128), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (149 / 256), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLLRR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) 3 = (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (37 / 64), (149 / 256), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) 3 = (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (149 / 256), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) 2 = (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) 2 = (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) 1 = (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) 1 = (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-17 / 64) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-17 / 64) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-1638027 / 6250000) true))))))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.witness (-17 / 64) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLRLL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-17 / 64) true)
        (Tree.split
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
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-17 / 64) true)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true)))))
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
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLRLRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (37 / 64), (149 / 256), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (37 / 64), (149 / 256), (17 / 64), (35 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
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
                      (Tree.witness (-39 / 64) true)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-1638027 / 6250000) true)))))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-17 / 64) true)
                    (Tree.witness (-60607241 / 100000000) true))))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-1638027 / 6250000) true)))))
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
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLRLRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (149 / 256), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (149 / 256), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLRLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) 3 = (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (37 / 64), (149 / 256), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) 3 = (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (149 / 256), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) 2 = (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) 2 = (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLRRLTree : Tree :=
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
                    (Tree.split
                      (Tree.witness (-17 / 64) true)
                      (Tree.split
                        (Tree.witness (192 / 41) true)
                        (Tree.split
                          (Tree.witness (-60607241 / 100000000) true)
                          (Tree.witness (-1638027 / 6250000) true))))
                    (Tree.witness (25000000 / 5300587) true)))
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
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (192 / 41) true)
                        (Tree.split
                          (Tree.witness (-60607241 / 100000000) true)
                          (Tree.witness (-1638027 / 6250000) true)))
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLRRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.witness (-13 / 48) true)
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLRRRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (37 / 64), (149 / 256), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (37 / 64), (149 / 256), (17 / 64), (35 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true))))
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
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (192 / 41) true)))))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-17 / 64) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-17 / 64) true)
                  (Tree.witness (-39 / 64) true))
                (Tree.witness (-60607241 / 100000000) true)))))
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true)))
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
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLRRRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (149 / 256), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (149 / 256), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLRRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) 3 = (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (37 / 64), (149 / 256), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) 3 = (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (149 / 256), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) 2 = (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) 2 = (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) 1 = (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) 1 = (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) 0 = (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) 0 = (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (35 / 128), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (35 / 128), (9 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (9 / 32)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (9 / 32)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (9 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLLR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLL_checked : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (9 / 32)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLL
private def cover5LLRRRRRRRLRRLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 43) true)
          (Tree.witness (-137 / 192) true))
        (Tree.witness (192 / 41) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-137 / 192) true)
        (Tree.witness (192 / 43) true))
      (Tree.split
        (Tree.witness (-23 / 32) true)
        (Tree.split
          (Tree.witness (192 / 47) true)
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 11) true)
              (Tree.witness (-23 / 32) true))
            (Tree.witness (-35 / 48) true))))))

private theorem cover5LLRRRRRRRLRRLRRLR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) 2 cover5LLRRRRRRRLRRLRRLRTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRRLRRLR_checked : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) := cover5LLRRRRRRRLRRLRRLR
private def cover5LLRRRRRRRRRRLRLLLLTree : Tree :=
  (Tree.witness (48 / 31) false)

private theorem cover5LLRRRRRRRRRRLRLLLL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 3 cover5LLRRRRRRRRRRLRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRRRRLRLLLRLLLTree : Tree :=
  (Tree.witness (64 / 41) false)

private theorem cover5LLRRRRRRRRRRLRLLLRLLL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) 1 cover5LLRRRRRRRRRRLRLLLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRRRRLRLLLRLLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (96 / 23) true)
    (Tree.split
      (Tree.split
        (Tree.witness (8 / 5) false)
        (Tree.split
          (Tree.witness (-5 / 16) true)
          (Tree.witness (64 / 15) true)))
      (Tree.witness (-65 / 192) true)))

private theorem cover5LLRRRRRRRRRRLRLLLRLLRLL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) 3 cover5LLRRRRRRRRRRLRLLLRLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRRRRLRLLLRLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 47) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 71) false)
              (Tree.witness (-17 / 48) true))
            (Tree.witness (-48 / 35) false)))
        (Tree.witness (64 / 15) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 47) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-21 / 64) true)
                  (Tree.witness (64 / 15) true))
                (Tree.split
                  (Tree.witness (-21 / 64) true)
                  (Tree.witness (96 / 23) true)))
              (Tree.witness (-67 / 192) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 35) false)
                (Tree.split
                  (Tree.witness (-21 / 64) true)
                  (Tree.witness (-127 / 192) true)))
              (Tree.witness (-23 / 64) true))
            (Tree.split
              (Tree.witness (-32 / 23) false)
              (Tree.witness (-11 / 32) true))))
        (Tree.witness (96 / 23) true)))
    (Tree.witness (-11 / 32) true))

private theorem cover5LLRRRRRRRRRRLRLLLRLLRLRL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (3 / 4), (13 / 16), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (3 / 4), (13 / 16), (1 / 2), (5 / 8)⟩ : Box) 4 cover5LLRRRRRRRRRRLRLLLRLLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRRRRLRLLLRLLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 41) false)
            (Tree.split
              (Tree.witness (-48 / 35) false)
              (Tree.witness (-1 / 3) true)))
          (Tree.witness (-64 / 47) false))
        (Tree.split
          (Tree.witness (96 / 23) true)
          (Tree.witness (-192 / 139) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-31 / 96) true)
                  (Tree.witness (192 / 47) true))
                (Tree.split
                  (Tree.witness (-31 / 96) true)
                  (Tree.split
                    (Tree.witness (96 / 23) true)
                    (Tree.split
                      (Tree.witness (192 / 47) true)
                      (Tree.split
                        (Tree.witness (-48 / 35) false)
                        (Tree.witness (-31 / 96) true))))))
              (Tree.witness (-65 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-61 / 192) true)
                  (Tree.split
                    (Tree.witness (-29 / 96) true)
                    (Tree.witness (-48 / 35) false)))
                (Tree.split
                  (Tree.witness (-61 / 192) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (4) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-29 / 96) true)
                          (Tree.split
                            (Tree.witness (-5 / 16) true)
                            (Tree.witness (192 / 47) true)))
                        (Tree.witness (-31 / 96) true)))
                    (Tree.witness (-192 / 137) false))))
              (Tree.witness (-1 / 3) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 35) false)
              (Tree.witness (-1 / 3) true))
            (Tree.split
              (Tree.witness (-48 / 35) false)
              (Tree.witness (-21 / 64) true))))
        (Tree.split
          (Tree.witness (192 / 47) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 137) false)
              (Tree.witness (192 / 47) true))
            (Tree.split
              (Tree.witness (-192 / 139) false)
              (Tree.split
                (Tree.witness (-192 / 137) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 47) true)
                    (Tree.witness (-192 / 139) false))
                  (Tree.witness (96 / 23) true))))))))
    (Tree.witness (-21 / 64) true))

private theorem cover5LLRRRRRRRRRRLRLLLRLLRLRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (13 / 16), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (13 / 16), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) 4 cover5LLRRRRRRRRRRLRLLLRLLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRRRRLRLLLRLLRLR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) 3 = (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (3 / 4), (13 / 16), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) 3 = (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (13 / 16), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRRRRLRLLLRLLRLRL) (hr.symm ▸ cover5LLRRRRRRRRRRLRLLLRLLRLRR)


private theorem cover5LLRRRRRRRRRRLRLLLRLLRL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) 2 = (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) 2 = (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRRRRLRLLLRLLRLL) (hr.symm ▸ cover5LLRRRRRRRRRRLRLLLRLLRLR)

private def cover5LLRRRRRRRRRRLRLLLRLLRRTree : Tree :=
  (Tree.witness (96 / 23) true)

private theorem cover5LLRRRRRRRRRRLRLLLRLLRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-3 / 16), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-3 / 16), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) 2 cover5LLRRRRRRRRRRLRLLLRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRRRRLRLLLRLLR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) 1 = (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) 1 = (⟨(-3 / 16), (-1 / 8), (-3 / 16), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRRRRLRLLLRLLRL) (hr.symm ▸ cover5LLRRRRRRRRRRLRLLLRLLRR)


private theorem cover5LLRRRRRRRRRRLRLLLRLL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) 0 = (⟨(-1 / 4), (-3 / 16), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) 0 = (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRRRRLRLLLRLLL) (hr.symm ▸ cover5LLRRRRRRRRRRLRLLLRLLR)

private def cover5LLRRRRRRRRRRLRLLLRLRTree : Tree :=
  (Tree.witness (192 / 119) false)

private theorem cover5LLRRRRRRRRRRLRLLLRLR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (5 / 8), (3 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (5 / 8), (3 / 4)⟩ : Box) 0 cover5LLRRRRRRRRRRLRLLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRRRRLRLLLRL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (3 / 4)⟩ : Box) 4 = (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (3 / 4)⟩ : Box) 4 = (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (3 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRRRRLRLLLRLL) (hr.symm ▸ cover5LLRRRRRRRRRRLRLLLRLR)

private def cover5LLRRRRRRRRRRLRLLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (96 / 61) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 139) false)
          (Tree.witness (-5 / 16) true))
        (Tree.split
          (Tree.witness (-48 / 35) false)
          (Tree.witness (-5 / 16) true))))
    (Tree.witness (64 / 41) false))

private theorem cover5LLRRRRRRRRRRLRLLLRRLL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 1 cover5LLRRRRRRRRRRLRLLLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRRRRLRLLLRRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (48 / 31) false)
        (Tree.split
          (Tree.witness (-59 / 192) true)
          (Tree.split
            (Tree.witness (96 / 23) true)
            (Tree.split
              (Tree.witness (96 / 23) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 47) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-7 / 24) true)
                      (Tree.split
                        (Tree.witness (192 / 47) true)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (4) true)
                            (Tree.split
                              (Tree.witness (-29 / 96) true)
                              (Tree.witness (192 / 47) true)))
                          (Tree.witness (-59 / 192) true))))
                    (Tree.witness (96 / 23) true)))
                (Tree.witness (-59 / 192) true))))))
      (Tree.witness (-1 / 3) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (64 / 41) false))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (48 / 31) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (48 / 31) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-19 / 64) true)
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-7 / 24) true)
                            (Tree.split
                              (Tree.witness (-29 / 96) true)
                              (Tree.witness (4) true)))
                          (Tree.witness (-59 / 192) true))
                        (Tree.witness (-7 / 24) true)))
                    (Tree.witness (4) true)))
                (Tree.witness (-59 / 192) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-29 / 96) true)
                    (Tree.witness (48 / 31) false))
                  (Tree.split
                    (Tree.witness (-19 / 64) true)
                    (Tree.split
                      (Tree.witness (4) true)
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (4) true)
                            (Tree.split
                              (Tree.split
                                (Tree.witness (-55 / 192) true)
                                (Tree.witness (-24 / 17) false))
                              (Tree.witness (192 / 47) true)))
                          (Tree.witness (-55 / 192) true))
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-24 / 17) false)
                            (Tree.split
                              (Tree.witness (-55 / 192) true)
                              (Tree.witness (4) true)))
                          (Tree.witness (-19 / 64) true))))))
                (Tree.witness (-59 / 192) true))))))
      (Tree.witness (-21 / 64) true)))

private theorem cover5LLRRRRRRRRRRLRLLLRRLRLL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 3 cover5LLRRRRRRRRRRLRLLLRRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRRRRLRLLLRRLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 35) false)
              (Tree.witness (-21 / 64) true))
            (Tree.witness (-29 / 96) true))
          (Tree.witness (-64 / 47) false))
        (Tree.split
          (Tree.witness (48 / 31) false)
          (Tree.witness (-48 / 35) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-32 / 23) false)
                (Tree.split
                  (Tree.witness (-61 / 192) true)
                  (Tree.split
                    (Tree.witness (-19 / 64) true)
                    (Tree.witness (-192 / 139) false))))
              (Tree.witness (-1 / 3) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-7 / 24) true)
                (Tree.split
                  (Tree.witness (-61 / 192) true)
                  (Tree.split
                    (Tree.witness (-29 / 96) true)
                    (Tree.witness (-192 / 139) false))))
              (Tree.witness (-21 / 64) true)))
          (Tree.witness (-192 / 137) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 137) false)
                  (Tree.witness (96 / 23) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (4) true)
                    (Tree.witness (-32 / 23) false))
                  (Tree.witness (192 / 47) true)))
              (Tree.witness (4) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 137) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-192 / 137) false)
                        (Tree.witness (-19 / 64) true))
                      (Tree.split
                        (Tree.witness (-32 / 23) false)
                        (Tree.witness (-29 / 96) true)))
                    (Tree.witness (-32 / 23) false))
                  (Tree.split
                    (Tree.witness (192 / 47) true)
                    (Tree.witness (-32 / 23) false))))
              (Tree.witness (192 / 125) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 139) false)
              (Tree.split
                (Tree.witness (-32 / 23) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 49) true)
                      (Tree.witness (-192 / 137) false))
                    (Tree.witness (-192 / 139) false))
                  (Tree.witness (4) true))))
            (Tree.witness (-24 / 17) false)))))
    (Tree.witness (-31 / 96) true))

private theorem cover5LLRRRRRRRRRRLRLLLRRLRLRL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (7 / 8), (15 / 16), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (7 / 8), (15 / 16), (1 / 2), (5 / 8)⟩ : Box) 4 cover5LLRRRRRRRRRRLRLLLRRLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRRRRLRLLLRRLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-24 / 17) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-19 / 64) true)
          (Tree.witness (-192 / 139) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-32 / 23) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-32 / 23) false)
                        (Tree.witness (-29 / 96) true))
                      (Tree.witness (-24 / 17) false))
                    (Tree.witness (-192 / 139) false))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (4) true)
                      (Tree.split
                        (Tree.witness (-192 / 137) false)
                        (Tree.witness (4) true)))
                    (Tree.witness (-32 / 23) false))))
              (Tree.split
                (Tree.witness (48 / 31) false)
                (Tree.split
                  (Tree.witness (-61 / 192) true)
                  (Tree.witness (48 / 31) false))))
            (Tree.split
              (Tree.split
                (Tree.witness (-32 / 23) false)
                (Tree.split
                  (Tree.witness (-192 / 137) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-32 / 23) false)
                        (Tree.witness (192 / 127) false))
                      (Tree.witness (-24 / 17) false))
                    (Tree.witness (-32 / 23) false))))
              (Tree.split
                (Tree.witness (-19 / 64) true)
                (Tree.split
                  (Tree.witness (-61 / 192) true)
                  (Tree.split
                    (Tree.witness (-29 / 96) true)
                    (Tree.split
                      (Tree.witness (32 / 21) false)
                      (Tree.witness (-19 / 64) true)))))))
          (Tree.witness (-192 / 137) false))))
    (Tree.witness (-61 / 192) true))

private theorem cover5LLRRRRRRRRRRLRLLLRRLRLRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (15 / 16), (1), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (15 / 16), (1), (1 / 2), (5 / 8)⟩ : Box) 4 cover5LLRRRRRRRRRRLRLLLRRLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRRRRLRLLLRRLRLR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 3 = (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (7 / 8), (15 / 16), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 3 = (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (15 / 16), (1), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRRRRLRLLLRRLRLRL) (hr.symm ▸ cover5LLRRRRRRRRRRLRLLLRRLRLRR)


private theorem cover5LLRRRRRRRRRRLRLLLRRLRL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 2 = (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 2 = (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRRRRLRLLLRRLRLL) (hr.symm ▸ cover5LLRRRRRRRRRRLRLLLRRLRLR)

private def cover5LLRRRRRRRRRRLRLLLRRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (192 / 47) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 47) true)
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 23) true)
              (Tree.split
                (Tree.witness (192 / 47) true)
                (Tree.split
                  (Tree.witness (-32 / 23) false)
                  (Tree.witness (192 / 47) true))))
            (Tree.witness (64 / 15) true)))
        (Tree.witness (192 / 47) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (4) true)
              (Tree.witness (-192 / 139) false))
            (Tree.witness (96 / 23) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (4) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-24 / 17) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (192 / 49) true)
                        (Tree.witness (-32 / 23) false))
                      (Tree.witness (192 / 47) true)))
                  (Tree.witness (4) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 139) false)
                  (Tree.split
                    (Tree.witness (-32 / 23) false)
                    (Tree.split
                      (Tree.witness (-24 / 17) false)
                      (Tree.witness (192 / 47) true))))
                (Tree.witness (-24 / 17) false)))
            (Tree.witness (192 / 47) true)))
        (Tree.witness (96 / 25) true))))

private theorem cover5LLRRRRRRRRRRLRLLLRRLRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-3 / 16), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-3 / 16), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 2 cover5LLRRRRRRRRRRLRLLLRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRRRRLRLLLRRLR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 1 = (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 1 = (⟨(-3 / 16), (-1 / 8), (-3 / 16), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRRRRLRLLLRRLRL) (hr.symm ▸ cover5LLRRRRRRRRRRLRLLLRRLRR)


private theorem cover5LLRRRRRRRRRRLRLLLRRL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 0 = (⟨(-1 / 4), (-3 / 16), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 0 = (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRRRRLRLLLRRLL) (hr.symm ▸ cover5LLRRRRRRRRRRLRLLLRRLR)

private def cover5LLRRRRRRRRRRLRLLLRRRTree : Tree :=
  (Tree.witness (48 / 31) false)

private theorem cover5LLRRRRRRRRRRLRLLLRRR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (5 / 8), (3 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (5 / 8), (3 / 4)⟩ : Box) 0 cover5LLRRRRRRRRRRLRLLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRRRRLRLLLRR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 2), (3 / 4)⟩ : Box) 4 = (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 2), (3 / 4)⟩ : Box) 4 = (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 2), (3 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRRRRLRLLLRRL) (hr.symm ▸ cover5LLRRRRRRRRRRLRLLLRRR)


private theorem cover5LLRRRRRRRRRRLRLLLR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 3 = (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 3 = (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRRRRLRLLLRL) (hr.symm ▸ cover5LLRRRRRRRRRRLRLLLRR)


private theorem cover5LLRRRRRRRRRRLRLLL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 2 = (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 2 = (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRRRRLRLLLL) (hr.symm ▸ cover5LLRRRRRRRRRRLRLLLR)

private def cover5LLRRRRRRRRRRLRLLRTree : Tree :=
  (Tree.witness (48 / 11) true)

private theorem cover5LLRRRRRRRRRRLRLLR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 2 cover5LLRRRRRRRRRRLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRRRRLRLL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (0), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 4), (0), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 1 = (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 4), (0), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 1 = (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (0), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRRRRLRLLL) (hr.symm ▸ cover5LLRRRRRRRRRRLRLLR)

public theorem cover5LLRRRRRRRRRRLRLL_checked : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (0), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := cover5LLRRRRRRRRRRLRLL
private def cover7RRLRLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192) true)
              (Tree.witness (41 / 192) false))
            (Tree.witness (41 / 192) false))
          (Tree.witness (-96) true))
        (Tree.split
          (Tree.witness (37 / 192) false)
          (Tree.witness (64) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) false)
            (Tree.witness (-59 / 64) true))
          (Tree.witness (-50000000 / 18699419) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) false)
            (Tree.split
              (Tree.split
                (Tree.witness (19 / 96) false)
                (Tree.split
                  (Tree.witness (-61 / 64) true)
                  (Tree.witness (5 / 24) false)))
              (Tree.witness (-175 / 192) true)))
          (Tree.witness (-50000000 / 18699419) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (19 / 96) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) false)
              (Tree.split
                (Tree.witness (-96) true)
                (Tree.witness (-50000000 / 18699419) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (35 / 192) false)
                (Tree.witness (-77 / 96) true))
              (Tree.split
                (Tree.witness (1 / 6) false)
                (Tree.witness (-91 / 96) true)))))
        (Tree.split
          (Tree.witness (1 / 6) false)
          (Tree.split
            (Tree.witness (-64 / 23) false)
            (Tree.witness (11 / 64) false))))
      (Tree.split
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.split
            (Tree.witness (-50000000 / 18699419) false)
            (Tree.witness (-95 / 96) true)))
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.witness (-64 / 23) false)))))

private theorem cover7RRLRLLLLLL : Exterior false false false (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 0 cover7RRLRLLLLLLTree (by decide +kernel)

private def cover7RRLRLLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-85 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.witness (192) true)
              (Tree.witness (-155 / 192) true))
            (Tree.witness (-57 / 64) true)))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (48) true)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (15679283 / 100000000) false))))
      (Tree.split
        (Tree.witness (-169 / 192) true)
        (Tree.split
          (Tree.witness (-15 / 16) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 7) true)
                (Tree.split
                  (Tree.witness (-169 / 192) true)
                  (Tree.split
                    (Tree.witness (-59 / 64) true)
                    (Tree.witness (-192 / 71) false))))
              (Tree.split
                (Tree.split
                  (Tree.witness (-15 / 16) true)
                  (Tree.witness (31 / 192) false))
                (Tree.witness (-185 / 192) true)))
            (Tree.witness (-61 / 64) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-57 / 64) true)
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (-191 / 192) true)))

private theorem cover7RRLRLLLLLR : Exterior false false false (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound false false false (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 cover7RRLRLLLLLRTree (by decide +kernel)


private theorem cover7RRLRLLLLL : Exterior false false false (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover7RRLRLLLLLL) (hr.symm ▸ cover7RRLRLLLLLR)

private def cover7RRLRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-96 / 35) false)
      (Tree.split
        (Tree.witness (96) true)
        (Tree.witness (-192 / 71) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192) true)
              (Tree.split
                (Tree.witness (64) true)
                (Tree.witness (-163 / 192) true)))
            (Tree.witness (64) true))
          (Tree.split
            (Tree.split
              (Tree.witness (192) true)
              (Tree.split
                (Tree.witness (192 / 5) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (96 / 5) true))))
            (Tree.witness (192 / 5) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 17) false)
              (Tree.witness (-175 / 192) true))
            (Tree.witness (24) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 23) false)
              (Tree.split
                (Tree.witness (64 / 3) true)
                (Tree.witness (-43 / 48) true)))
            (Tree.witness (24) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-23 / 32) true)
            (Tree.split
              (Tree.witness (96) true)
              (Tree.witness (-5 / 6) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 5) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (-157 / 192) true)
                    (Tree.witness (15679283 / 100000000) false))))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.witness (48) true)
              (Tree.split
                (Tree.witness (24) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-5 / 6) true))))))
        (Tree.split
          (Tree.witness (-13 / 16) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 31) false)
              (Tree.witness (-1) true))
            (Tree.split
              (Tree.witness (-32 / 11) false)
              (Tree.witness (-41 / 48) true)))))))

private theorem cover7RRLRLLLLR : Exterior false false false (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) :=
  check_sound false false false (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) 4 cover7RRLRLLLLRTree (by decide +kernel)


private theorem cover7RRLRLLLL : Exterior false false false (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover7RRLRLLLLL) (hr.symm ▸ cover7RRLRLLLLR)

private def cover7RRLRLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (13 / 64) false)
        (Tree.split
          (Tree.split
            (Tree.witness (5 / 24) false)
            (Tree.witness (-64 / 23) false))
          (Tree.split
            (Tree.witness (1 / 6) false)
            (Tree.split
              (Tree.witness (-48 / 17) false)
              (Tree.witness (17 / 96) false)))))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.witness (11 / 64) false)
            (Tree.witness (-3) false))
          (Tree.witness (1 / 6) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (31 / 192) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (11 / 64) false)
                      (Tree.witness (-48 / 17) false))
                    (Tree.witness (1 / 6) false)))
                (Tree.witness (1 / 6) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (-91 / 96) true)
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.witness (15679283 / 100000000) false))))
          (Tree.witness (15679283 / 100000000) false)))
      (Tree.witness (15679283 / 100000000) false)))

private theorem cover7RRLRLLLRL : Exterior false false false (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) :=
  check_sound false false false (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) 4 cover7RRLRLLLRLTree (by decide +kernel)

private def cover7RRLRLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-32 / 11) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-32 / 11) false)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-192 / 61) false)))
        (Tree.witness (-32 / 11) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 61) false)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-192 / 59) false)))
        (Tree.witness (-64 / 21) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 7) true)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (64 / 3) true))
          (Tree.witness (31 / 192) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 65) false)
              (Tree.split
                (Tree.witness (192 / 13) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-63 / 64) true)
                      (Tree.witness (-96 / 31) false))
                    (Tree.witness (13 / 96) false)))))
            (Tree.witness (192 / 11) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-32 / 9) false)
              (Tree.witness (13 / 96) false))
            (Tree.split
              (Tree.witness (-192 / 61) false)
              (Tree.witness (32 / 3) true)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (64 / 3) true)
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 61) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.split
              (Tree.witness (-3) false)
              (Tree.split
                (Tree.witness (-24 / 7) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-192 / 55) false))
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-96 / 29) false)))))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-192 / 47) false))))))

private theorem cover7RRLRLLLRR : Exterior false false false (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) :=
  check_sound false false false (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) 4 cover7RRLRLLLRRTree (by decide +kernel)


private theorem cover7RRLRLLLR : Exterior false false false (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover7RRLRLLLRL) (hr.symm ▸ cover7RRLRLLLRR)


private theorem cover7RRLRLLL : Exterior false false false (⟨(0), (1 / 2), (0), (1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1 / 2), (0), (1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover7RRLRLLLL) (hr.symm ▸ cover7RRLRLLLR)

private def cover7RRLRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.witness (-50000000 / 18699419) false))
            (Tree.witness (-192 / 67) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.witness (-50000000 / 18699419) false))
            (Tree.witness (-96 / 31) false)))
        (Tree.witness (-1) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.split
                (Tree.witness (-192 / 67) false)
                (Tree.witness (-1) true))))
          (Tree.witness (-1) true))
        (Tree.witness (-1) true)))
    (Tree.split
      (Tree.witness (-192 / 71) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) false)
                (Tree.witness (-1) true))
              (Tree.split
                (Tree.witness (-192 / 71) false)
                (Tree.witness (-43 / 48) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 71) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (16) true)
                    (Tree.witness (-185 / 192) true))
                  (Tree.witness (-1) true)))
              (Tree.witness (-32 / 11) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 23) false)
                (Tree.witness (-1) true))
              (Tree.witness (-192 / 59) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 35) false)
                (Tree.witness (-1) true))
              (Tree.witness (-3) false))))
        (Tree.split
          (Tree.split
            (Tree.witness (-173 / 192) true)
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.witness (-16 / 5) false)))
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.witness (-192 / 175) true))))))

private theorem cover7RRLRLLRL : Exterior false false false (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false false false (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 cover7RRLRLLRLTree (by decide +kernel)

private def cover7RRLRLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 35) false)
            (Tree.split
              (Tree.witness (91 / 96) false)
              (Tree.witness (19 / 96) false)))
          (Tree.witness (-192 / 71) false))
        (Tree.split
          (Tree.witness (13 / 64) false)
          (Tree.witness (-192 / 65) false)))
      (Tree.split
        (Tree.witness (-192 / 61) false)
        (Tree.witness (59 / 64) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.witness (-48 / 43) true))
        (Tree.split
          (Tree.witness (1 / 6) false)
          (Tree.witness (-192 / 61) false)))
      (Tree.witness (-64 / 17) false)))

private theorem cover7RRLRLLRRLL : Exterior false false false (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 0 cover7RRLRLLRRLLTree (by decide +kernel)

private def cover7RRLRLLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (11 / 64) false)
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (1 / 6) false)))
              (Tree.witness (-1) true))
            (Tree.witness (-1) true))
          (Tree.split
            (Tree.witness (-96 / 31) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.witness (-16 / 5) false)
                      (Tree.witness (-1) true))))
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.split
                      (Tree.witness (13 / 16) false)
                      (Tree.witness (-1) true)))))
              (Tree.witness (-1) true))))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (83 / 96) false)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (29 / 192) false))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (85 / 96) false)
              (Tree.witness (-1) true))
            (Tree.witness (-1) true))
          (Tree.split
            (Tree.witness (-96 / 31) false)
            (Tree.witness (-1) true)))
        (Tree.split
          (Tree.witness (1 / 6) false)
          (Tree.split
            (Tree.witness (41 / 48) false)
            (Tree.split
              (Tree.witness (77 / 96) false)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (15679283 / 100000000) false))))))))
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 187) true)
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.witness (-1) true)
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (11 / 64) false)
            (Tree.witness (15679283 / 100000000) false))))))

private theorem cover7RRLRLLRRLR : Exterior false false false (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound false false false (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 cover7RRLRLLRRLRTree (by decide +kernel)


private theorem cover7RRLRLLRRL : Exterior false false false (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover7RRLRLLRRLL) (hr.symm ▸ cover7RRLRLLRRLR)

private def cover7RRLRLLRRRTree : Tree :=
  (Tree.split
    (Tree.witness (-192 / 65) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 17) false)
              (Tree.split
                (Tree.witness (48 / 5) true)
                (Tree.witness (-192 / 59) false)))
            (Tree.witness (-64 / 21) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 31) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (48 / 5) true)
                    (Tree.witness (13 / 96) false))
                  (Tree.witness (51 / 64) false))
                (Tree.witness (-192 / 49) false)))
            (Tree.witness (-24 / 7) false)))
        (Tree.witness (-48 / 13) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 65) false)
              (Tree.witness (-1) true))
            (Tree.witness (-16 / 5) false))
          (Tree.witness (-4) false))
        (Tree.witness (-192 / 53) false))))

private theorem cover7RRLRLLRRR : Exterior false false false (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) :=
  check_sound false false false (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) 4 cover7RRLRLLRRRTree (by decide +kernel)


private theorem cover7RRLRLLRR : Exterior false false false (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover7RRLRLLRRL) (hr.symm ▸ cover7RRLRLLRRR)


private theorem cover7RRLRLLR : Exterior false false false (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover7RRLRLLRL) (hr.symm ▸ cover7RRLRLLRR)


private theorem cover7RRLRLL : Exterior false false false (⟨(0), (1 / 2), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(0), (1 / 2), (0), (1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1 / 2), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover7RRLRLLL) (hr.symm ▸ cover7RRLRLLR)

private def cover7RRLRLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-63 / 64) true)
                      (Tree.witness (-192 / 7) true))
                    (Tree.witness (19 / 96) false))
                  (Tree.witness (-1) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 53) false)
                    (Tree.split
                      (Tree.witness (-1) true)
                      (Tree.witness (-48) true)))
                  (Tree.witness (-1) true)))
              (Tree.witness (-13 / 16) true)))
          (Tree.split
            (Tree.witness (31 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (31 / 192) false)
                  (Tree.witness (-96 / 35) false))
                (Tree.split
                  (Tree.witness (11 / 64) false)
                  (Tree.witness (-192 / 191) true)))
              (Tree.witness (1 / 6) false))))
        (Tree.witness (-1) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (48 / 13) false)
                  (Tree.witness (-1) true))
                (Tree.witness (-1) true))
              (Tree.witness (-1) true)))
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (37 / 192) false)
                  (Tree.witness (-1) true))
                (Tree.witness (-64 / 59) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1) true))))))
        (Tree.witness (-1) true)))
    (Tree.witness (-83 / 96) true))

private theorem cover7RRLRLRLLL : Exterior false false false (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) :=
  check_sound false false false (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) 4 cover7RRLRLRLLLTree (by decide +kernel)

private def cover7RRLRLRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-64) true)
            (Tree.split
              (Tree.witness (192) true)
              (Tree.witness (192 / 59) false)))
          (Tree.witness (-192) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 67) false)
            (Tree.split
              (Tree.split
                (Tree.witness (64) true)
                (Tree.witness (-192 / 67) false))
              (Tree.split
                (Tree.witness (64 / 21) false)
                (Tree.witness (-192 / 61) false))))
          (Tree.witness (96) true)))
      (Tree.witness (-192 / 65) false))
    (Tree.split
      (Tree.split
        (Tree.witness (24 / 7) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 19) false)
                (Tree.witness (-50000000 / 38852541) true))
              (Tree.split
                (Tree.witness (192 / 53) false)
                (Tree.witness (-50000000 / 38852541) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 19) false)
                (Tree.split
                  (Tree.witness (96 / 29) false)
                  (Tree.split
                    (Tree.witness (-192 / 185) true)
                    (Tree.witness (-96 / 31) false))))
              (Tree.witness (192 / 59) false)))
          (Tree.witness (64) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.witness (-16 / 5) false))
        (Tree.split
          (Tree.witness (-48 / 47) true)
          (Tree.witness (-3) false)))))

private theorem cover7RRLRLRLLRL : Exterior false false false (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 0 cover7RRLRLRLLRLTree (by decide +kernel)

private def cover7RRLRLRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-27 / 32) true)
          (Tree.witness (192 / 67) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (-43 / 48) true)
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (-31 / 32) true)
                  (Tree.witness (15679283 / 100000000) false))))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.witness (32) true)
              (Tree.witness (192 / 65) false))
            (Tree.witness (192 / 73) false))))
      (Tree.split
        (Tree.witness (-59 / 64) true)
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.split
            (Tree.witness (-192 / 59) false)
            (Tree.witness (-1) true)))))
    (Tree.split
      (Tree.witness (192 / 71) false)
      (Tree.split
        (Tree.witness (-1) true)
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 11) false)
                (Tree.witness (-1) true))
              (Tree.witness (-64 / 59) true))
            (Tree.witness (-1) true))))))

private theorem cover7RRLRLRLLRR : Exterior false false false (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) :=
  check_sound false false false (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 0 cover7RRLRLRLLRRTree (by decide +kernel)


private theorem cover7RRLRLRLLR : Exterior false false false (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) 4 = (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) 4 = (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover7RRLRLRLLRL) (hr.symm ▸ cover7RRLRLRLLRR)


private theorem cover7RRLRLRLL : Exterior false false false (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover7RRLRLRLLL) (hr.symm ▸ cover7RRLRLRLLR)

private def cover7RRLRLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.split
              (Tree.witness (-12 / 11) true)
              (Tree.split
                (Tree.witness (35 / 192) false)
                (Tree.witness (-32 / 31) true))))
          (Tree.witness (15679283 / 100000000) false)))
      (Tree.split
        (Tree.witness (35 / 192) false)
        (Tree.split
          (Tree.witness (-48 / 47) true)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) true)
              (Tree.witness (15679283 / 100000000) false))))))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover7RRLRLRLRL : Exterior false false false (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) :=
  check_sound false false false (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) 4 cover7RRLRLRLRLTree (by decide +kernel)

private def cover7RRLRLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 21) false)
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-16 / 5) false))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-192 / 53) false)))
      (Tree.witness (-192 / 59) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 77) true)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-96 / 31) false))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-96 / 79) true))))
          (Tree.split
            (Tree.witness (-64 / 49) true)
            (Tree.split
              (Tree.witness (-24 / 7) false)
              (Tree.split
                (Tree.witness (192 / 61) false)
                (Tree.witness (-192 / 59) false)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-48 / 37) true))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.witness (-192 / 145) true)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-4 / 3) true))))))
      (Tree.witness (-50000000 / 38852541) true)))

private theorem cover7RRLRLRLRRL : Exterior false false false (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 0 cover7RRLRLRLRRLTree (by decide +kernel)

private def cover7RRLRLRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-192 / 53) false)))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 29) false)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-192 / 187) true)))
            (Tree.witness (-1) true))
          (Tree.split
            (Tree.witness (-16 / 5) false)
            (Tree.split
              (Tree.split
                (Tree.witness (23 / 192) false)
                (Tree.witness (-192 / 55) false))
              (Tree.split
                (Tree.witness (11 / 96) false)
                (Tree.witness (-1) true)))))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (-192 / 55) false)
            (Tree.witness (15679283 / 100000000) false)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (32 / 11) false)
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (192 / 67) false))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-32 / 29) true)
          (Tree.split
            (Tree.witness (-48 / 13) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-1) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (1 / 12) false))
                (Tree.witness (-50000000 / 38852541) true)))))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (-192 / 49) false)
            (Tree.witness (5 / 64) false))))))

private theorem cover7RRLRLRLRRR : Exterior false false false (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) :=
  check_sound false false false (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 0 cover7RRLRLRLRRRTree (by decide +kernel)


private theorem cover7RRLRLRLRR : Exterior false false false (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) 4 = (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) 4 = (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover7RRLRLRLRRL) (hr.symm ▸ cover7RRLRLRLRRR)


private theorem cover7RRLRLRLR : Exterior false false false (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover7RRLRLRLRL) (hr.symm ▸ cover7RRLRLRLRR)


private theorem cover7RRLRLRL : Exterior false false false (⟨(1 / 2), (1), (0), (1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(1 / 2), (1), (0), (1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover7RRLRLRLL) (hr.symm ▸ cover7RRLRLRLR)

private def cover7RRLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1) true)
      (Tree.split
        (Tree.witness (-192 / 181) true)
        (Tree.witness (-1) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.split
                (Tree.witness (1 / 6) false)
                (Tree.witness (-48 / 43) true)))
            (Tree.witness (-64 / 61) true))
          (Tree.witness (-96 / 91) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-1) true))
          (Tree.witness (-1) true)))
      (Tree.split
        (Tree.witness (-50000000 / 38852541) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (-192 / 55) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-24 / 7) false)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-48 / 13) false)))
            (Tree.witness (-50000000 / 38852541) true))
          (Tree.witness (-50000000 / 38852541) true)))))

private theorem cover7RRLRLRR : Exterior false false false (⟨(1 / 2), (1), (1 / 2), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false false false (⟨(1 / 2), (1), (1 / 2), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 cover7RRLRLRRTree (by decide +kernel)


private theorem cover7RRLRLR : Exterior false false false (⟨(1 / 2), (1), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(1 / 2), (1), (0), (1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(1 / 2), (1), (1 / 2), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(1 / 2), (1), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover7RRLRLRL) (hr.symm ▸ cover7RRLRLRR)


private theorem cover7RRLRL : Exterior false false false (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(0), (1 / 2), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(1 / 2), (1), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover7RRLRLL) (hr.symm ▸ cover7RRLRLR)

private def cover7RRLRRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-185 / 192) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-89 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 5) true)
                  (Tree.witness (-175 / 192) true))
                (Tree.witness (-185 / 192) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-91 / 96) true)
                        (Tree.split
                          (Tree.witness (192 / 5) true)
                          (Tree.witness (-185 / 192) true)))
                      (Tree.witness (3 / 32) false))
                    (Tree.witness (-11 / 12) true))
                  (Tree.witness (-59 / 64) true))
                (Tree.witness (-1) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 3) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-163 / 192) true)
                      (Tree.witness (17 / 192) false))
                    (Tree.witness (-43 / 48) true)))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-175 / 192) true)
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (16) true)
                            (Tree.witness (-95 / 96) true))
                          (Tree.witness (-1) true))
                        (Tree.witness (192 / 89) false)))
                    (Tree.witness (-63 / 64) true))
                  (Tree.witness (-63 / 64) true)))))
          (Tree.split
            (Tree.witness (-31 / 32) true)
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (16) true)
                  (Tree.witness (-63 / 64) true))
                (Tree.witness (-1) true)))))
        (Tree.witness (-7 / 8) true))
      (Tree.witness (-1) true)))

private theorem cover7RRLRRLLL : Exterior false false false (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false false false (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 3 cover7RRLRRLLLTree (by decide +kernel)

private def cover7RRLRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (3 / 32) false)
        (Tree.split
          (Tree.witness (-191 / 192) true)
          (Tree.witness (3 / 32) false)))
      (Tree.witness (19 / 192) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.witness (-1 / 4) true))
        (Tree.witness (-1) true))
      (Tree.witness (-1) true)))

private theorem cover7RRLRRLLRL : Exterior false false false (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) :=
  check_sound false false false (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) 4 cover7RRLRRLLRLTree (by decide +kernel)

private def cover7RRLRRLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (3 / 32) false)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 13) true)
              (Tree.witness (17 / 192) false))
            (Tree.split
              (Tree.split
                (Tree.witness (13 / 192) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-187 / 192) true)
                    (Tree.witness (32 / 3) true))
                  (Tree.witness (1 / 16) false)))
              (Tree.witness (11 / 192) false))))
        (Tree.witness (13 / 192) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-89 / 96) true)
                  (Tree.witness (3 / 32) false))
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (192 / 17) true))))
              (Tree.witness (-61 / 64) true))
            (Tree.witness (-1) true))
          (Tree.split
            (Tree.witness (48 / 5) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.split
                    (Tree.witness (-191 / 192) true)
                    (Tree.witness (192 / 19) true)))
                (Tree.witness (-1) true))
              (Tree.witness (-1) true))))
        (Tree.split
          (Tree.witness (3 / 32) false)
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 5) true)
              (Tree.witness (17 / 192) false))
            (Tree.split
              (Tree.split
                (Tree.witness (11 / 192) false)
                (Tree.split
                  (Tree.witness (96 / 13) true)
                  (Tree.witness (5 / 96) false)))
              (Tree.witness (5 / 96) false))))))
    (Tree.split
      (Tree.witness (13 / 192) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (3 / 32) false)
                (Tree.witness (-1) true))
              (Tree.witness (-1) true))
            (Tree.witness (-1) true)))
        (Tree.witness (1 / 16) false))))

private theorem cover7RRLRRLLRRL : Exterior false false false (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 0 cover7RRLRRLLRRLTree (by decide +kernel)

private def cover7RRLRRLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (1 / 24) false))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-1) true))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.witness (-1) true)
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (7 / 192) false))
            (Tree.witness (-1638027 / 6250000) true)))))
    (Tree.split
      (Tree.witness (5 / 192) false)
      (Tree.witness (-1) true)))

private theorem cover7RRLRRLLRRR : Exterior false false false (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) :=
  check_sound false false false (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 0 cover7RRLRRLLRRRTree (by decide +kernel)


private theorem cover7RRLRRLLRR : Exterior false false false (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover7RRLRRLLRRL) (hr.symm ▸ cover7RRLRRLLRRR)


private theorem cover7RRLRRLLR : Exterior false false false (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover7RRLRRLLRL) (hr.symm ▸ cover7RRLRRLLRR)


private theorem cover7RRLRRLL : Exterior false false false (⟨(0), (1 / 2), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1 / 2), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover7RRLRRLLL) (hr.symm ▸ cover7RRLRRLLR)

private def cover7RRLRRLRLTree : Tree :=
  (Tree.witness (-1) true)

private theorem cover7RRLRRLRL : Exterior false false false (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false false false (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 3 cover7RRLRRLRLTree (by decide +kernel)

private def cover7RRLRRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (3 / 32) false)
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (17 / 192) false)))
                (Tree.witness (-1) true))
              (Tree.witness (-1) true))))
        (Tree.witness (-1) true))
      (Tree.witness (-1) true))
    (Tree.witness (-1) true))

private theorem cover7RRLRRLRRL : Exterior false false false (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) :=
  check_sound false false false (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) 4 cover7RRLRRLRRLTree (by decide +kernel)

private def cover7RRLRRLRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1) true)
      (Tree.split
        (Tree.split
          (Tree.witness (32 / 3) true)
          (Tree.witness (-185 / 192) true))
        (Tree.witness (-1) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (5 / 48) false)
                (Tree.witness (96 / 11) true))
              (Tree.witness (17 / 192) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (96 / 13) true))
              (Tree.split
                (Tree.witness (19 / 192) false)
                (Tree.split
                  (Tree.witness (37 / 48) false)
                  (Tree.split
                    (Tree.witness (3 / 4) false)
                    (Tree.witness (-1) true))))))
          (Tree.split
            (Tree.witness (17 / 192) false)
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.witness (5 / 64) false))))
        (Tree.witness (-1) true))
      (Tree.split
        (Tree.split
          (Tree.witness (8) true)
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 9) true)
              (Tree.witness (5 / 64) false))
            (Tree.witness (-96 / 23) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (6) true)
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (48 / 7) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (64 / 9) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.witness (3 / 64) false))
            (Tree.witness (-1) true))))))

private theorem cover7RRLRRLRRRLLL : Exterior false false false (⟨(0), (1 / 4), (1 / 2), (3 / 4), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(0), (1 / 4), (1 / 2), (3 / 4), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 2 cover7RRLRRLRRRLLLTree (by decide +kernel)

private def cover7RRLRRLRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1) true)
      (Tree.split
        (Tree.split
          (Tree.witness (139 / 192) false)
          (Tree.witness (-1) true))
        (Tree.witness (-1) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (47 / 64) false))
              (Tree.witness (73 / 96) false))
            (Tree.witness (47 / 64) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.witness (19 / 192) false))
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (-64 / 15) false)))))
        (Tree.witness (-1) true))
      (Tree.split
        (Tree.split
          (Tree.witness (35 / 48) false)
          (Tree.witness (-96 / 25) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (32 / 5) true)))
            (Tree.witness (17 / 24) false))
          (Tree.witness (-1) true)))))

private theorem cover7RRLRRLRRRLLR : Exterior false false false (⟨(0), (1 / 4), (3 / 4), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(0), (1 / 4), (3 / 4), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 2 cover7RRLRRLRRRLLRTree (by decide +kernel)


private theorem cover7RRLRRLRRRLL : Exterior false false false (⟨(0), (1 / 4), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 1 = (⟨(0), (1 / 4), (1 / 2), (3 / 4), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 1 = (⟨(0), (1 / 4), (3 / 4), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1 / 4), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover7RRLRRLRRRLLL) (hr.symm ▸ cover7RRLRRLRRRLLR)

private def cover7RRLRRLRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1) true)
      (Tree.split
        (Tree.witness (-1) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (17 / 192) false)
              (Tree.witness (-4) false))
            (Tree.witness (3 / 32) false))
          (Tree.witness (-1) true))))
    (Tree.split
      (Tree.witness (-1) true)
      (Tree.split
        (Tree.witness (-1) true)
        (Tree.split
          (Tree.witness (-192 / 49) false)
          (Tree.witness (-1) true)))))

private theorem cover7RRLRRLRRRLR : Exterior false false false (⟨(1 / 4), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(1 / 4), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 1 cover7RRLRRLRRRLRTree (by decide +kernel)


private theorem cover7RRLRRLRRRL : Exterior false false false (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 0 = (⟨(0), (1 / 4), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover7RRLRRLRRRLL) (hr.symm ▸ cover7RRLRRLRRRLR)

private def cover7RRLRRLRRRRTree : Tree :=
  (Tree.witness (-1) true)

private theorem cover7RRLRRLRRRR : Exterior false false false (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) :=
  check_sound false false false (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 0 cover7RRLRRLRRRRTree (by decide +kernel)


private theorem cover7RRLRRLRRR : Exterior false false false (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover7RRLRRLRRRL) (hr.symm ▸ cover7RRLRRLRRRR)


private theorem cover7RRLRRLRR : Exterior false false false (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover7RRLRRLRRL) (hr.symm ▸ cover7RRLRRLRRR)


private theorem cover7RRLRRLR : Exterior false false false (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover7RRLRRLRL) (hr.symm ▸ cover7RRLRRLRR)


private theorem cover7RRLRRL : Exterior false false false (⟨(0), (1 / 2), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(0), (1 / 2), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1 / 2), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover7RRLRRLL) (hr.symm ▸ cover7RRLRRLR)

private def cover7RRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1) true)
      (Tree.split
        (Tree.split
          (Tree.witness (1 / 12) false)
          (Tree.witness (-1) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (3 / 64) false)
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (1 / 24) false)))
            (Tree.split
              (Tree.witness (7 / 192) false)
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (1 / 32) false))))
          (Tree.witness (-1) true))))
    (Tree.witness (-1) true))

private theorem cover7RRLRRR : Exterior false false false (⟨(1 / 2), (1), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false false false (⟨(1 / 2), (1), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 cover7RRLRRRTree (by decide +kernel)


private theorem cover7RRLRR : Exterior false false false (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(0), (1 / 2), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(1 / 2), (1), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover7RRLRRL) (hr.symm ▸ cover7RRLRRR)


private theorem cover7RRLR : Exterior false false false (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover7RRLRL) (hr.symm ▸ cover7RRLRR)

public theorem cover7RRLR_checked : Exterior false false false (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (-1), (1)⟩ : Box) := cover7RRLR

end CFM.Six.PhaseCover
